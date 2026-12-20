import VoteBridgeRanges
import VoteBridgeDecision
import VoteBridgeGrid
import VoteBridgeTie

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

/-- The finite hypotheses in §§11 and 14. These concern bounded grids of
nonnegative integers, exact coefficient signs and rational inequalities. -/
structure IntegerChecks : Prop where
  packed : ∀ n, 5 ≤ n → n ≤ 100 → PackedChecks n
  tails : ∀ m, 3 ≤ m → m ≤ 32 → SmallChecks m

/-- The two smaller-field names in the reduction have positive equal
shares. At n=101 the ordinary sample can fall below 101, where the
appended branch of §11 applies with x=1. -/
theorem decision_from_checks (hi : IntegerChecks) (hr : RecurrenceBounds)
    (ha : AnalyticalBounds) (hn : 0 < n) : Conclusion A n := by
  by_cases hb : Fintype.card A = 2 ∨ n ≤ 4
  · exact initial hn hb
  by_cases hu : n ≤ 100
  · exact Table.cutoff_from_core hn (fun hs => core_of_grid hn (hi.packed n hs hu))
  apply cutoff_from_weak (by omega)
  intro l t he ht B _ _ _ hm _
  have hl : 91 ≤ l := by
    by_contra! h
    have hh : 10 ≤ t := by omega
    nlinarith
  rcases le_or_gt l 100 with hc|hc
  · exact weak_of_core (by omega) hm (core_of_grid (by omega) (hi.packed l (by omega) hc))
  exact weak_from_counts (by omega)
    (tests_give_counts (by omega) hm (all_fields hr ha hi.tails hc hm))

/-- Theorem 1 and the two directions in Theorem 2. Replacement above
the cutoff and the support restriction at equality are fields of the first
conclusion (TwoRegimes.above and TwoRegimes.rigid). -/
theorem paper (hi : IntegerChecks) (hr : RecurrenceBounds)
    (ha : AnalyticalBounds) (hn : 0 < n) :
    TwoRegimes A n (cutoff A n) ∧
    ∀ d : ℝ, 0 ≤ d →
      (Minimax (P A n) d ↔ d ≤ cutoff A n) ∧
      (Value A n d (bench A d) ↔ cutoff A n ≤ d) ∧
      (d < cutoff A n →
        (∃ v, Value A n d v ∧ bench A d < v) ∧
        ∀ p i, Worst (P A n) d p i → Unique p i) := by
  have hc : Conclusion A n := decision_from_checks hi hr ha hn
  exact ⟨hc.1,fun d hd => ⟨minimax_iff hc hd,value_iff hc hd,
    fun hu => ⟨strict_value hn hd hu,hc.2 d hd hu⟩⟩⟩

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.decision_from_checks
#print axioms Votes.Phase.Sparse.paper
