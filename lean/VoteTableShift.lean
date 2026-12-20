import VoteTableScalar

open Finset Function
noncomputable section
namespace Votes.Phase.Table
open Votes.Small Votes.Caps
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {k h l m r : ℕ} {x z y : ℝ}

theorem U_nn (k n e r : ℕ) : 0 ≤ U k n e r := by
  induction n using Nat.strong_induction_on generalizing r e with
  | h n ih =>
    cases n with
    | zero => rw [U];positivity
    | succ n =>
      rw [U]
      cases r with
      | zero => simp
      | succ r =>
        rw [Nat.cast_succ,add_sub_cancel_right]
        refine mul_nonneg (by positivity) (sum_nonneg fun i _ => ?_)
        split
        · exact mul_nonneg (by positivity) (ih (n-i) (by omega) _ _)
        exact le_rfl

theorem coef_nn (hz : 0 ≤ z) (n k h r : ℕ) : 0 ≤ coef n k h r z := by
  rw [coef]
  split
  · refine mul_nonneg (by positivity) ?_
    rw [outer]
    refine sum_nonneg fun i _ => ?_
    split
    · exact mul_nonneg (by positivity) (U_nn _ _ _ _)
    exact le_rfl
  exact le_rfl

theorem v_nn (hz : 0 ≤ z) (hx : 1 ≤ x) (n r : ℕ) : 0 ≤ v n r z x := by
  have hx' : 0 ≤ x := by linarith
  unfold v run
  refine sum_nonneg fun k _ => sum_nonneg fun h _ => ?_
  by_cases hh : h ≤ k
  · have hh' : (h:ℝ) ≤ k := Nat.cast_le.mpr hh
    exact mul_nonneg (coef_nn hz n k h r)
      (mul_nonneg (by positivity) (sub_nonneg.mpr
        (hh'.trans (le_mul_of_one_le_left (by positivity) hx))))
  simp [coef,hh]

theorem outer_one (hk : 0 < k) (l e r : ℕ) :
    outer k l e r 1 = U k l e (↑(r+1):ℝ) := by
  let L := List.replicate r ()
  let w : Unit → ℝ := fun _ => 1
  have hf : (L.filter (fun i => decide (w i = 1))).length = r := by simp [w,L]
  have h : ∀ i ∈ L, w i = 1 ∨ w i = 0 := fun _ _ => Or.inl rfl
  have he := outer_eq () hk h l e
  rw [hf] at he
  change outer k l e r (w ()) = _
  rw [←he,←boxAvg_eq hk,boxAvg]
  simp only [kernel,kernel_power hk h,hf,power]
  rfl

theorem outer_zero (hk : 0 < k) (l e r : ℕ) : outer k l e r 0 = U k l e r := by
  rw [outer,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos l))]
  · simp only [Nat.zero_le,if_true,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul,
      Nat.sub_zero]
    simp [hk.ne]
  intro i _ hi
  simp [zero_pow hi]

end Votes.Phase.Table
#print axioms Votes.Phase.Table.v_nn
#print axioms Votes.Phase.Table.outer_one
#print axioms Votes.Phase.Table.outer_zero

