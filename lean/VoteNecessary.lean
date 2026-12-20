import VoteLead
open Filter Topology

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

variable [Nonempty A]

def trial (R : Rule A n) (d h : ℝ) := (d + h) * (1 - response R h)

theorem trial_zero (R : Rule A n) (d : ℝ) : trial R d 0 = bench A d := by
  rw [trial, response_zero, add_zero, bench]

theorem trial_identity (R : Rule A n) (d h : ℝ) :
    trial R d h = u A * ∑ i, risk R (lead i h) d i := by
  simp only [lead_risk, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one]
  unfold trial response
  rw [mul_left_comm (u A), mul_sub (u A)]
  have ht : u A * Fintype.card A = 1 := by rw [mul_comm]; exact size_u A
  rw [ht]

theorem trial_deriv (R : Rule A n) (d : ℝ) :
    HasDerivAt (trial R d) (1 - u A - d * advantage R) 0 := by
  refine (((hasDerivAt_id' (0 : ℝ)).const_add d).fun_mul
    ((response_deriv R).const_sub 1)).congr_deriv ?_
  rw [response_zero]; ring

/-- The average of the m signed perturbation risks has a local maximum at zero
for any benchmark rule. This is an equality condition for arbitrary rules. -/
theorem necessary {R : Rule A n} {d : ℝ} (hb : Bounds R d (bench A d)) :
    d * advantage R = 1 - u A := by
  have hmax : IsLocalMax (trial R d) 0 := by
    filter_upwards [lead_valid (A := A)] with h ok
    rw [trial_zero, trial_identity]
    calc
      _ ≤ u A * ∑ _ : A, bench A d :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum (fun i _ => hb ⟨lead i h, ok i, lead_total i h⟩ i)) (u_pos A).le
      _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_comm (u A)]
        change size A * u A * bench A d = _
        rw [size_u, one_mul]
  exact (sub_eq_zero.mp (hmax.hasDerivAt_eq_zero (trial_deriv R d))).symm

variable [Nontrivial A]

theorem cutoff_lower (hn : 0 < n) {R : Rule A n} {d : ℝ} (hd : 0 ≤ d)
    (hb : Bounds R d (bench A d)) : cutoff A n ≤ d := by
  apply (div_le_iff₀ (slope_pos hn)).mpr
  rw [← necessary hb]
  exact mul_le_mul_of_nonneg_left (advantage_le R) hd

theorem impossible_below (hn : 0 < n) (R : Rule A n) {d : ℝ} (hd : 0 ≤ d)
    (h : d < cutoff A n) : ∃ p : Dist A, ∃ i, bench A d < risk R p.val d i := by
  by_contra! ha
  exact h.not_ge (cutoff_lower hn (R := R) hd ha)

theorem rigidity (hn : 0 < n) {R : Rule A n}
    (hb : Bounds R (cutoff A n) (bench A (cutoff A n))) : top R := by
  apply (advantage_eq_iff R).mp
  apply mul_left_cancel₀ (cutoff_pos (A := A) hn).ne'
  rw [necessary hb, cutoff, div_mul_cancel₀ _ (slope_pos hn).ne']

theorem top_only_at_cutoff (hn : 0 < n) {R : Rule A n} (hR : top R)
    {d : ℝ} (hb : Bounds R d (bench A d)) : d = cutoff A n := by
  apply (eq_div_iff (slope_pos hn).ne').mpr
  rw [← (advantage_eq_iff R).mpr hR, necessary hb]

theorem plurality_fails_above (hn : 0 < n) {d : ℝ} (hd : cutoff A n < d) :
    ∃ p : Dist A, ∃ i, bench A d < risk (plurality (n := n)) p.val d i := by
  by_contra! ha
  exact hd.ne (top_only_at_cutoff hn plurality_top ha).symm

end Votes

#print axioms Votes.necessary
#print axioms Votes.impossible_below
#print axioms Votes.rigidity
#print axioms Votes.plurality_fails_above
