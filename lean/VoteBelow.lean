import VoteIncumbent

open Finset Function
noncomputable section
namespace Votes.Phase
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

/-- All three pivot inequalities, with arbitrary outside weights and ties. -/
theorem pivots (hn : 0 < n) : PivotInputs A n :=
  after_challenger (Caps.incumbent A hn)

theorem middle_all (hn : 0 < n) : MiddleTest (P A (n+1)) :=
  middle hn (pivot_tests (pivots hn))

/-- Below the proposed cutoff, plurality is minimax for arbitrary numbers of
alternatives and voters. Every worst comparison has a strict leader, and
the lower bound separating the value from the uniform benchmark is strict. -/
theorem below (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d) (hu : d < cutoff A n) :
    Minimax (P A n) d ∧ (∀ p i, Worst (P A n) d p i → Unique p i) ∧
    ∃ g : ℝ, bench A d < g ∧ ∀ S : Rule A n, ∀ B, Bounds S d B → g ≤ B :=
  below_from_incumbent hn (fun _ _ => Caps.incumbent A (by omega)) hd hu

theorem through_cutoff (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ cutoff A n) :
    Minimax (P A n) d := by
  by_cases hs : Fintype.card A = 2 ∨ n ≤ 4
  · exact (initial hn hs).1.minimax d hd hu
  cases n with
  | zero => omega
  | succ k => exact (below_only (by omega) (middle_all (by omega)) hd hu).1

/-- Only the leading comparison at the boundary remains as a hypothesis. -/
theorem cutoff_from_leader (hn : 0 < n)
    (ht : 3 ≤ Fintype.card A → 5 ≤ n → TopAlternative A n) : Conclusion A n :=
  two_obligations hn (fun _ _ => Caps.incumbent A (by omega)) ht

end Votes.Phase
#print axioms Votes.Phase.pivots
#print axioms Votes.Phase.middle_all
#print axioms Votes.Phase.below
#print axioms Votes.Phase.through_cutoff
#print axioms Votes.Phase.cutoff_from_leader
