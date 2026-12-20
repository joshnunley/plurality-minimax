import VoteDelta

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

namespace Small

variable {p : Dist A} {s : Finset A} {i a : A} {R : Rule A n} {l e : ℝ}

/-- All derivatives except at the two endpoints have the opposite sign
under the reverse transfer. -/
theorem reverse_change (R : Rule A n) (p : Dist A) (i a j : A) :
    change R p (move i a) j = -change R p (move a i) j := by
  have h : move i a = (fun k => -1 * move a i k + 0 * move a i k) := by
    funext k; unfold move; ring
  rw [h, change_mix, zero_mul, neg_one_mul, add_zero]

theorem moment_shift (ht : TransferSigns R) (ha : Leads p a)
    (hi : 0 < p.val i) (hla : p.val i < p.val a) :
    ∑ j, p.val j * change R p (move i a) j ≤
      (p.val i - p.val a) * change R p (move i a) i := by
  have hv := move_tangent hi (hi.trans hla)
  have hx (j : A) (_ : j ∈ univ) (hj : j ≠ i) :
      (p.val j - p.val a) * change R p (move i a) j ≤ 0 := by
    by_cases hja : j = a
    · subst j; rw [sub_self, zero_mul]
    rw [reverse_change]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha j))
      (neg_nonneg.mpr (ht.weak p a i hla.le j hja))
  have he : ∑ j, (p.val j - p.val a) * change R p (move i a) j ≤
      (p.val i - p.val a) * change R p (move i a) i := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    exact add_le_of_nonpos_left (sum_nonpos fun j hj => hx j (mem_univ j) (mem_erase.mp hj).1)
  simpa only [sub_mul, sum_sub_distrib, ← mul_sum, total_change R hv, mul_zero, sub_zero] using he

omit [DecidableEq A] in
theorem exclude_own (R : Rule A n) (p : Dist A) (i : A) {a : A} (ha : Leads p a) :
    0 ≤ (p.val a - p.val i) * (1 - law R p.val i) + (p.val i - welfare R p) := by
  have ht : (p.val a - p.val i) * law R p.val i ≤
      ∑ j, (p.val a - p.val j) * law R p.val j :=
    single_le_sum (f := fun j => (p.val a - p.val j) * law R p.val j)
      (fun j _ => mul_nonneg (sub_nonneg.mpr (ha j)) (law_nn R p j)) (mem_univ i)
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_law R _ p.total, mul_one] at ht
  unfold welfare
  linarith

theorem numerator_lower (ht : TransferSigns R) (ha : Leads p a)
    (hi : 0 < p.val i) (hla : p.val i < p.val a) (hq : law R p.val i < 1) :
    (1 - law R p.val i + law R p.val a) * (1 - law R p.val i) ≤
      marginD R p i (move i a) * (1 - law R p.val i) +
        (p.val i - welfare R p) * change R p (move i a) i := by
  have hia : i ≠ a := fun he => hla.ne (congrArg p.val he)
  have he : move i a i = 1 := by simp [move, pure, hia.symm]
  have hD : 0 < change R p (move i a) i := by
    rw [reverse_change]
    exact neg_pos.mpr (ht.strict p a i hi hla)
  rw [marginD, he, move_payoff]
  linarith only [mul_le_mul_of_nonneg_right (moment_shift ht ha hi hla)
    (sub_nonneg.mpr hq.le), mul_nonneg (exclude_own R p i ha) hD.le]

theorem strict_algebra {q a d r l e z : ℝ} (hq : q < 1) (hr : 1 < r)
    (ha : 1 - q ≤ (r-1)*a) (hd : 0 < d) (hb : (r-1)*l*d ≤ 1)
    (he : 0 < e) (hz : (1-q+a)*(1-q) ≤ z) :
    0 < z / (1-q)^2 + (e-l*r)*d := by
  have hu := sub_pos.mpr hq
  have hv := sub_pos.mpr hr
  have ht : l * r * d * (1 - q) ≤ 1 - q + a := by
    apply le_of_mul_le_mul_left _ hv
    have hr₀ : 0 < r := by linarith
    linarith only [ha, mul_le_mul_of_nonneg_right hb (mul_pos hr₀ hu).le]
  have hg : l * r * d ≤ z / (1 - q)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hu), sq, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ht hu.le).trans hz
  linarith only [hg, mul_pos he hd]

variable [Nonempty A]

/-- It suffices to bound the transfer slope out of a largest share
toward a smallest positive one on each face. The number l is the
cutoff divided by m-1. -/
def MinimumBound (R : Rule A n) (l : ℝ) :=
  ∀ (s : Finset A) (p : Dist A), OnFace s p → (∀ j ∈ s, 0 < p.val j) →
    ∀ a i, i ∈ s → Leads p a → p.val i < p.val a → (∀ j ∈ s, p.val i ≤ p.val j) →
      ((s.card : ℝ) - 1) * l * change R p (move i a) i ≤ 1

theorem smallest_excluded (hn : 0 < n) (ht : TransferSigns (P A n))
    (hm : MinimumBound (P A n) l) (he : 0 < e) (hr : 1 < (s.card : ℝ))
    (hp : Admits (P A n) s i p) (hs : ∀ j ∈ s, 0 < p.val j) (hi : i ∈ s)
    (ha : Leads p a) (hla : p.val i < p.val a) (hmin : ∀ j ∈ s, p.val i ≤ p.val j)
    (hbest : Best (P A n) s i l e p) : False := by
  have hpos := hs i hi
  have ham : a ∈ s := by
    by_contra h
    exact (hpos.trans hla).ne' (hp.1 a h)
  have hD : 0 < change (P A n) p (move i a) i := by
    rw [reverse_change]
    exact neg_pos.mpr (ht.strict p a i hpos hla)
  have hd := best_delta hr hp hbest (move_tangent hpos (hpos.trans hla))
    (Or.inl (min_strict hn hp.1 hmin ham hla))
  have hq := below hr hp.2
  exact (strict_algebra hq hr (other_max hn hp.1 ha hi) hD
    (hm s p hp.1 hs a i hi ha hla hmin) he (numerator_lower ht ha hpos hla hq)).not_ge hd

end Small
end Votes

#print axioms Votes.Small.smallest_excluded
