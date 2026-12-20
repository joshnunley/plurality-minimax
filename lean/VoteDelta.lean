import VoteObjective
import VoteGap
open Filter Topology

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

namespace Small
section
omit [DecidableEq A]

def marginD (R : Rule A n) (p : Dist A) (i : A) (v : A → ℝ) :=
  v i - ∑ j, v j * law R p.val j - ∑ j, p.val j * change R p v j

def delta (R : Rule A n) (p : Dist A) (i : A) (r l e : ℝ) (v : A → ℝ) :=
  (marginD R p i v * (1 - law R p.val i) +
    (p.val i - welfare R p) * change R p v i) / (1 - law R p.val i) ^ 2 +
      (e - l * r) * change R p v i

theorem margin_deriv (R : Rule A n) (p : Dist A) (i : A) (v : A → ℝ) :
    HasDerivAt (fun t => risk R (shift p v t) 0 i) (marginD R p i v) 0 := by
  have hx (j : A) := (shift_deriv p v j).fun_mul (law_deriv R p v j)
  have ht := HasDerivAt.fun_sum (u := univ)
    (A := fun j t => shift p v t j * law R (shift p v t) j) (fun j _ => hx j)
  simp only [risk, zero_mul, add_zero]
  refine ((shift_deriv p v i).sub ht).congr_deriv ?_
  rw [sum_add_distrib, shift_zero, marginD, sub_add_eq_sub_sub]

theorem delta_deriv (R : Rule A n) (p : Dist A) (i : A) (r l e : ℝ)
    (v : A → ℝ) (h : law R p.val i < 1) :
    HasDerivAt (fun t => cost R i r l e (shift p v t)) (delta R p i r l e v) 0 := by
  have hq := law_deriv R p v i
  have hx := margin_deriv R p i v
  have he : 1 - law R (shift p v 0) i ≠ 0 := by rw [shift_zero]; exact (sub_pos.mpr h).ne'
  refine (((hx.fun_div (hq.const_sub 1) he).add
    (((hq.const_mul r).const_sub 1).const_mul l)).add
      ((hq.sub_const 1).const_mul e)).congr_deriv ?_
  simp only [delta, shift_zero, risk, welfare, zero_mul, add_zero]
  ring

theorem delta_mix (R : Rule A n) (p : Dist A) (i : A) (r l e : ℝ)
    (v w : A → ℝ) (a b : ℝ) :
    delta R p i r l e (fun j => a * v j + b * w j) =
      a * delta R p i r l e v + b * delta R p i r l e w := by
  have hx : ∑ j, (a * v j + b * w j) * law R p.val j =
      a * ∑ j, v j * law R p.val j + b * ∑ j, w j * law R p.val j := by
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  have hy : ∑ j, p.val j * change R p (fun j => a * v j + b * w j) j =
      a * ∑ j, p.val j * change R p v j + b * ∑ j, p.val j * change R p w j := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [change_mix]; ring
  unfold delta marginD
  rw [hx, hy, change_mix]
  ring

theorem increase {f : ℝ → ℝ} {x : ℝ} (hf : HasDerivAt f x 0) (hx : 0 < x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < f t := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [ht,hf.tendsto_slope_zero_right.eventually (lt_mem_nhds hx)] with t hp h
  change 0 < t⁻¹ • (f (0 + t) - f 0) at h
  rw [zero_add, smul_eq_mul] at h
  exact sub_pos.mp (pos_of_mul_pos_right h (inv_pos.mpr hp).le)

variable {p : Dist A} {s : Finset A} {i : A} {R : Rule A n} {l e : ℝ}

theorem best_delta (hr : 1 < (s.card : ℝ)) (hp : Admits R s i p)
    (hm : Best R s i l e p) {v : A → ℝ} (hv : Tangent p v)
    (hok : (s.card : ℝ) * law R p.val i < 1 ∨ change R p v i < 0) :
    delta R p i s.card l e v ≤ 0 := by
  by_contra! h
  have hx := increase (delta_deriv R p i s.card l e v (below hr hp.2)) h
  have hq := law_deriv R p v i
  have hlim : ∀ᶠ t in 𝓝[>] (0 : ℝ), (s.card : ℝ) * law R (shift p v t) i ≤ 1 := by
    rcases hok with h₁|h₂
    · have he : (s.card : ℝ) * law R (shift p v 0) i < 1 := by rwa [shift_zero]
      exact (((hq.const_mul (s.card : ℝ)).continuousAt.eventually_lt_const he).mono
        (fun _ ht => ht.le)).filter_mono nhdsWithin_le_nhds
    · filter_upwards [increase hq.neg (neg_pos.mpr h₂)] with t ht
      simp only [Pi.neg_apply, neg_lt_neg_iff, shift_zero] at ht
      exact (mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg _)).trans hp.2
  have hd := (shift_valid hv).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t, ht, hval, hbetter⟩ := (hlim.and (hd.and hx)).exists
  have hs : OnFace s ⟨shift p v t, hval, shift_total hv t⟩ := by
    intro j hj
    change shift p v t j = 0
    simp [shift, hp.1 j hj, hv.support j (hp.1 j hj)]
  rw [shift_zero] at hbetter
  exact hbetter.not_ge (hm _ ⟨hs,ht⟩)

theorem zero_level (hr : 1 < (s.card : ℝ)) (hp : Admits R s i p)
    (hm : Best R s i l e p) {v w : A → ℝ} (hv : Tangent p v) (hw : Tangent p w)
    (hz : change R p v i = 0) (hn : change R p w i < 0) :
    delta R p i s.card l e v = 0 := by
  by_contra h
  let k := (1 - delta R p i s.card l e w) / delta R p i s.card l e v
  have hc := best_delta hr hp hm (tangent_mix hv hw k 1)
    (Or.inr (by rw [change_mix, hz, mul_zero, zero_add, one_mul]; exact hn))
  rw [delta_mix, show k * delta R p i s.card l e v =
      1 - delta R p i s.card l e w from div_mul_cancel₀ _ h] at hc
  linarith

end
end Small
end Votes

#print axioms Votes.Small.zero_level
