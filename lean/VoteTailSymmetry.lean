import VoteTailReflect

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem weight_compare {k h : ℕ} (hk : 1 ≤ k) (hj : n-h ≤ k*h)
    (hx : 0 ≤ x) (hu : x ≤ 1) :
    binWeight k (-x) n h ≤ binWeight k x n h := by
  simp only [binWeight,←sub_eq_add_neg,sub_neg_eq_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (bin_reflect_power hk hj hx hu) (Nat.cast_nonneg _)

theorem upper_opposite {k h : ℕ} (hk : 1 ≤ k) (hh : h ≤ n) (hj : n-h ≤ k*h) :
    2 * upperPoly k (n+1) h 0 ≤
    upperPoly k (n+1) h 1 + upperPoly k (n+1) h (-1) := by
  let F := fun x => upperPoly k (n+1) h x + upperPoly k (n+1) h (-x)
  have he (x : ℝ) : HasDerivAt F
      (↑(n+1)*binWeight k x n h + ↑(n+1)*binWeight k (-x) n h * (-1)) x :=
    (upper_deriv k x n h hh).add
      ((upper_deriv k (-x) n h hh).comp x (hasDerivAt_id' x).neg)
  have hm : MonotoneOn F (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u _ => (he u).continuousAt.continuousWithinAt)
    · exact fun u _ => (he u).differentiableAt.differentiableWithinAt
    intro u hu
    have ht := (interior_subset hu : u ∈ Set.Icc (0:ℝ) 1)
    rw [(he u).deriv]
    linarith only [mul_le_mul_of_nonneg_left (weight_compare hk hj ht.1 ht.2)
      (Nat.cast_nonneg (α:=ℝ) (n+1))]
  have h₁ := hm (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [F,neg_zero,two_mul] using h₁

theorem upper_minus (k : ℝ) (n h : ℕ) : upperPoly k n h (-1) = 0 := by
  unfold upperPoly binSum
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : h < j
  · have hh : j ≠ 0 := by omega
    simp [binWeight,zero_pow hh]
  simp [hj]

theorem bin_constant (k x : ℝ) (n : ℕ) :
    binSum k n (fun _ => 1) x = (k+1)^n := by
  induction n with
  | zero => simp [binSum,binWeight]
  | succ n ih =>
    rw [sum_step,ih,pow_succ]
    ring

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.upper_opposite
#print axioms Votes.Phase.Sparse.upper_minus
#print axioms Votes.Phase.Sparse.bin_constant

