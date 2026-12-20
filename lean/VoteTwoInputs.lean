import VoteReversal

open Finset Function
noncomputable section
namespace Votes.Phase

variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

def Challenger (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ {p q : Dist A} {i a j : A}, Raise p q i → a ≠ i → j ≠ i → a ≠ j →
    0 < p.val i → 0 < p.val j → p.val j ≤ p.val a →
    pivot p n a i * pivot q n j i ≤ pivot p n j i * pivot q n a i

def Incumbent (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ {p q : Dist A} {i a j : A}, Raise p q i → a ≠ i → j ≠ i → a ≠ j →
    0 < p.val j → p.val j ≤ p.val a → p.val a ≤ p.val i →
    pivot p n i a * pivot q n i j ≤ pivot p n i j * pivot q n i a

theorem after_reversal (hc : Challenger A n) (hi : Incumbent A n) : PivotInputs A n :=
  ⟨fun h a b c e f g => hc h a b c e f g,
    fun h a _ c => Caps.reversal h a c,fun h a b c e f g => hi h a b c e f g⟩

end Votes.Phase
#print axioms Votes.Phase.after_reversal

