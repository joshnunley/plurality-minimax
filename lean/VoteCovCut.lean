import VoteCovariance

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

/-- Force arbitrary positions. The price is reduced by the fraction
of ordinary positions. The cutoff uses the original number of ballots. -/
def Reduced (p : Dist A) (a b : A) (n : ℕ) :=
  ∀ s : Fin n → Bool, p.val b * ((n:ℝ)-times s) * balance p a b s ≤
    n * cutoff A n * gain p a s b

theorem from_reduced {q : Dist A} (hn : 0 < n) (hp : Profile p a b)
    (hq : q.val = mix a r p.val) (hr : 0 < r) (hu : r ≤ 1) (ht : Reduced p a b n) :
    1-law (P A n) q.val a + law (P A n) q.val b ≤
      cutoff A n * change (P A n) q (move b a) b := by
  have hb := hp.2.1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (mul_pos hb (mul_pos hn' hr))
  rw [mul_assoc (p.val b),show p.val b * (n * r) * (cutoff A n * change (P A n) q (move b a) b) =
      (n:ℝ) * cutoff A n * (r * p.val b * change (P A n) q (move b a) b) by ring]
  apply le_trans (mul_le_mul_of_nonneg_left (covariance hn hp hq hr hu) hb.le)
  rw [mix_change hb hp.2.2.1 hq,mul_sum,mul_sum]
  refine sum_le_sum fun s _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (ht s) (coeff_nn hr.le hu s)]

theorem cutoff_from_reduced (hn : 0 < n)
    (ht : 3 ≤ Fintype.card A → 5 ≤ n →
      ∀ (p : Dist A) (a b : A), Profile p a b → Reduced p a b n) :
    Conclusion A n := by
  apply Pack.cutoff_from_packed hn
  intro hm hk q a b hb hab hl hc
  obtain ⟨p,r,hp,hr,hu,hq⟩ := to_tie hb hab hl hc
  have hh := from_reduced hn hp hq hr hu (ht hm hk p a b hp)
  have hd : 0 < change (P A n) q (move b a) b := by
    rw [reverse_change]
    exact neg_pos.mpr ((transfers hn).strict q a b hb hab)
  exact hh.trans_lt (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (sub_pos.mpr hab)) hd)

end Votes.Phase.Force
#print axioms Votes.Phase.Force.cutoff_from_reduced

