import VoteRunnerOrder

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [Nontrivial A] in
theorem extraMass_nn (e : A) (s l : ℕ) : 0 ≤ extraMass e s l :=
  sum_nonneg fun _ _ => extra_nonneg _ _ _

omit [Nontrivial A] in
theorem extraPeak_nn (e : A) (s l : ℕ) : 0 ≤ extraPeak e s l :=
  sum_nonneg fun _ _ => mul_nonneg (extra_nonneg _ _ _) (Nat.cast_nonneg _)

omit [Nontrivial A] in
theorem extraMass_next (e : A) {s : ℕ} (h : 0 < extraMass e s (l+1)) :
    0 < extraMass e (s+1) l := by
  have ht : ∃ x : Sample (others e) (l+1), 0 < winExtra e s x := by
    by_contra! hn
    exact h.not_ge (sum_nonpos fun i _ => hn i)
  obtain ⟨x,hx⟩ := ht
  let y := dropOne 0 x
  have hy : peak y ≤ s := (drop_range 0 x).1.trans ((extra_pos _ _ _).mp hx)
  exact ((extra_pos e (s+1) y).mpr (by omega)).trans_le
    (single_le_sum (f:=winExtra e (s+1)) (fun i _ => extra_nonneg _ _ _) (mem_univ y))

omit [Nontrivial A] in
theorem runner_step (e : A) [Nonempty (others e)] (s l : ℕ) :
    (l:ℝ) * extraPeak e s (l+1) * extraMass e (s+1) l ≤
    (↑(l+1):ℝ) * extraPeak e (s+1) l * extraMass e s (l+1) := by
  have hu : (l:ℝ) * extraPeak e s (l+1) ≤
      ∑ k : Fin (l+1), ∑ x : Sample (others e) (l+1),
        winExtra e s x * (peak (dropOne k x):ℝ) := by
    rw [extraPeak,mul_sum,sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm,←mul_sum]
    exact mul_le_mul_of_nonneg_left (drop_lower x) (extra_nonneg _ _ _)
  apply le_trans (mul_le_mul_of_nonneg_right hu (extraMass_nn _ _ _))
  have hh := sum_le_sum (s:=univ) fun k _ => drop_order e s (l:=l) k
  rw [←sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc] at hh
  exact hh

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.extraMass_next
#print axioms Votes.Phase.Sparse.runner_step

