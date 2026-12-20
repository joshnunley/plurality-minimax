import VoteChallenger

open Finset Function
noncomputable section
namespace Votes.Phase
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

theorem after_challenger (hi : Incumbent A n) : PivotInputs A n :=
  after_reversal (Caps.challenger A n) hi

theorem below_from_incumbent (hn : 0 < n)
    (hp : 3 ≤ Fintype.card A → 5 ≤ n → Incumbent A (n-1))
    {d : ℝ} (hd : 0 ≤ d) (hu : d < cutoff A n) :
    Minimax (P A n) d ∧ (∀ p i, Worst (P A n) d p i → Unique p i) ∧
    ∃ g : ℝ, bench A d < g ∧ ∀ S : Rule A n, ∀ B, Bounds S d B → g ≤ B :=
  rule_first hn (fun hc hs => after_challenger (hp hc hs)) hd hu

theorem two_obligations (hn : 0 < n)
    (hp : 3 ≤ Fintype.card A → 5 ≤ n → Incumbent A (n-1))
    (ht : 3 ≤ Fintype.card A → 5 ≤ n → TopAlternative A n) :
    Conclusion A n :=
  cutoff_from_tests hn (fun hc hs => after_challenger (hp hc hs)) ht

end Votes.Phase
#print axioms Votes.Phase.after_challenger
#print axioms Votes.Phase.below_from_incumbent
#print axioms Votes.Phase.two_obligations

