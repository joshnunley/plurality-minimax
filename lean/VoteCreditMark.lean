import VoteBallotCredit

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force

def votesWith (u : A → ℕ) (x : Sample A n) (i : A) := u i + count x i

def chances (p : Dist A) (u : A → ℕ) (n : ℕ) (j : A) :=
  avg p (fun x : Sample A n => election (votesWith u x) j)

omit [Nontrivial A] in
theorem every_winner {u : A → ℕ} {x : Sample A (n+1)} (hj : u j = 0)
    (h : count x j = 0) : j ∉ best (votesWith u x) := by
  intro hh
  have hz : peak x ≤ 0 := by
    apply Finset.sup_le_iff.mpr
    intro i _
    have hi := (best_iff (votesWith u x) j).mp hh i
    change u i + count x i ≤ u j + count x j at hi
    rw [hj,h] at hi
    exact (Nat.le_add_left _ _).trans hi
  exact (positive_peak (Nat.succ_pos n) x).not_ge hz

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.every_winner

