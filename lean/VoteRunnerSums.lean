import VoteRunnerSplit

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem net_by_count (e : A) [Nonempty (others e)] (n : ℕ) (f : ℕ → ℝ) :
    (∑ x : Sample A n, f (count x e)*netPrize e x) =
    ∑ s ∈ range (n+1), f s * sliceNet e n s := by
  symm
  calc
    _ = ∑ s ∈ range (n+1), ∑ x : Sample A n,
        f s * (if count x e = s then netPrize e x else 0) := by
      refine sum_congr rfl fun s hs => ?_
      rw [←net_split e s (Nat.le_of_lt_succ (mem_range.mp hs)),mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      have hx : count x e ∈ range (n+1) := mem_range.mpr
        (Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (by simp)))
      simp [mul_ite,hx]

theorem net_balance (hn : 0 < n) (e : A) [Nontrivial (others e)] :
    ∑ s ∈ range (n+1), sliceNet e n s = 0 := by
  simpa only [one_mul,net_zero hn e] using (net_by_count e n (fun _ => 1)).symm

theorem net_tail_eq (e : A) [Nonempty (others e)] (n h : ℕ) :
    (∑ x : Sample A n, if h < count x e then netPrize e x else 0) =
    ∑ s ∈ range (n+1) with h < s, sliceNet e n s := by
  rw [sum_filter]
  simpa only [ite_mul,one_mul,zero_mul] using net_by_count e n
    (fun s => if h < s then 1 else 0)

omit [Nontrivial A] in
theorem sliceMass_nn (e : A) (n s : ℕ) : 0 ≤ sliceMass e n s := by
  unfold sliceMass size
  positivity

omit [Nontrivial A] in
theorem base_tail (e : A) [Nontrivial (others e)] (n h : ℕ) :
    (∑ t ∈ range (n+1), sliceMass e n t) *
      (∑ t ∈ range (n+1) with h < t, baseExcess e n t) ≤
    (∑ t ∈ range (n+1), baseExcess e n t) *
      (∑ t ∈ range (n+1) with h < t, sliceMass e n t) := by
  apply weighted_tail
  intro s t hst _
  have hl : n-t ≤ n-s := Nat.sub_le_sub_left hst _
  have hh : slope (others e) (n-t) ≤ slope (others e) (n-s) :=
    monotone_nat_of_le_succ (slope_rises (others e)) hl
  unfold baseExcess
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (size_pos (others e)).le
    (mul_nonneg (sliceMass_nn e n s) (sliceMass_nn e n t)))]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.net_balance
#print axioms Votes.Phase.Sparse.net_tail_eq
#print axioms Votes.Phase.Sparse.base_tail

