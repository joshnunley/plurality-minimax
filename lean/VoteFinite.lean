import VoteBridge
import VoteVariance

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

/-- Looking only at the first ballot suffices at odds one, for every n+1. -/
def first : Rule A (n+1) := fun x => pure (x 0)

theorem first_law (p : Dist A) (i : A) :
    law (first (n := n)) p.val i = p.val i := by
  calc
    _ = ∑ z : A × Sample A n, p.val z.1 * mass p.val z.2 * (pure z.1).val i := by
      symm
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) _ _ fun z => ?_
      simp [mass, first, Fin.prod_univ_succ]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← sum_mul, ← mul_sum, sum_mass _ p.total, mul_one]
      simp [pure, mul_ite]

theorem first_benchmark [Nonempty A] :
    Bounds (first (A := A) (n := n)) 1 (bench A 1) := by
  intro p i
  simp only [risk, first_law, bench, ← sq]
  have hs := spread_nonneg p
  unfold squares at hs
  linarith

variable [Nontrivial A]

theorem cutoff_le_one (hn : 0 < n) : cutoff A n ≤ 1 := by
  cases n with
  | zero => omega
  | succ k => exact cutoff_lower (Nat.succ_pos k) zero_le_one first_benchmark

/-- Entry point for the finite theorem. The proposed cutoff is computed
from the uniform count experiment, so positivity and the upper bound
one are conclusions of the development. This file does not certify
the sign computations or the analytic derivative bound on faces. -/
theorem finite_theorem
    (hC : CrossTest A n)
    (hD : Small.MinimumBound (plurality (A := A) (n := n+1))
      (cutoff A (n+1) / (size A - 1)))
    (hH : Hazard (plurality (A := A) (n := n+1)) (cutoff A (n+1))) :
    TwoRegimes A (n+1) (cutoff A (n+1)) :=
  certified_rule (cutoff_pos (Nat.succ_pos _)) (cutoff_le_one (Nat.succ_pos _))
    hC hD hH

end Votes

#print axioms Votes.cutoff_le_one
#print axioms Votes.finite_theorem
