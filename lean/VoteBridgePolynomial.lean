import VoteBridgeDegree

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

namespace Deg
open Table

theorem moment (k l e : ℕ) (a : ℝ) : Deg l (fun r => U k l e (r+a)) := by
  induction l using Nat.strong_induction_on generalizing e a with
  | h l ih =>
    cases l with
    | zero => simp only [U];exact C _
    | succ l =>
      simp only [U, div_eq_mul_inv, mul_assoc]
      apply Deg.step
      apply Deg.scale
      refine Deg.sum (F:=fun i r => if i+1 ≤ k then
        (i.factorial:ℝ)⁻¹ * U k (l-i) (e+if i+1=k then 1 else 0) (r+a-1) else 0) ?_
      intro i hi
      by_cases h : i+1 ≤ k
      · simp only [if_pos h,add_sub_assoc]
        exact ((ih (l-i) (by omega) _ (a-1)).mono (by omega : l-i ≤ l)).scale _
      simp only [if_neg h]
      exact C _

theorem entry (k l e : ℕ) (z : ℝ) : Deg l (fun r => outer k l e r z) := by
  unfold outer
  refine Deg.sum (F:=fun j r => if j ≤ k then
    z^j / (j.factorial:ℝ) * U k (l-j) (e+if j=k then 1 else 0) r else 0) ?_
  intro j hj
  by_cases h : j ≤ k
  · simp only [if_pos h]
    apply Deg.scale
    simpa only [add_zero] using
      (moment k (l-j) (e+if j=k then 1 else 0) 0).mono (by omega : l-j ≤ l)
  simp only [if_neg h]
  exact C _

theorem cell (n k h : ℕ) (z : ℝ) : Deg (n-1) (fun r => coef n k h r z) := by
  by_cases ht : 0 < k ∧ h ≤ k ∧ k+h ≤ n
  · simp only [coef,if_pos ht]
    apply Deg.scale
    exact (entry _ _ _ _).mono (by omega)
  simp only [coef,if_neg ht]
  exact C _

theorem rows (n : ℕ) (z : ℝ) (f : ℕ → ℕ → ℝ) :
    Deg (n-1) (fun r => run n r z f) := by
  refine Deg.sum (F:=fun k r => ∑ h ∈ range (n+1), coef n k h r z * f k h) ?_
  intro k _
  refine Deg.sum (F:=fun h r => coef n k h r z * f k h) ?_
  intro h _
  simpa only [mul_comm (f k h)] using (cell n k h z).scale (f k h)

theorem normalized (n : ℕ) (z x w : ℝ) (hn : 0 < n) :
    Deg (2*n) (fun r => w * (((r+3)^(n-1) * (x+1+r+z) * v n r z x) -
      x * base n r * ((x+1+r+z)^n - diff n r z x))) := by
  have hs : Deg 1 (fun r => x+1+r+z) := by
    simpa only [←add_assoc, add_comm _ (x+1)] using X (x+1+z)
  have hv : Deg (n-1) (fun r => v n r z x) := rows n z _
  have hb : Deg (n-1) (fun r => base n r) := rows n 1 _
  have hd : Deg n (fun r => diff n r z x) := (rows n z _).mono (by omega)
  apply Deg.scale
  exact ((((X 3).pow (n-1)).mul hs).mul hv).mono (by omega) |>.sub
    (((hb.scale x).mul ((hs.pow n).sub hd)).mono (by omega))

end Deg

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.Deg.moment
#print axioms Votes.Phase.Sparse.Deg.rows
#print axioms Votes.Phase.Sparse.Deg.normalized
