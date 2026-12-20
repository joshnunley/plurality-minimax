import VoteAtomChain

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

/-- The event that a rival wins at a specified margin over a. -/
def rivalEvent (a : A) (k : ℕ) (v : A → ℕ) :=
  ∃ b, a ≠ b ∧ b ∈ best v ∧ v b = v a + k

omit [Nontrivial A] [Fintype A] in
theorem chain_hit {x : Sample A l} (hx : ∀ i, x i ≠ a) {h : ℕ} (hh : h ≤ l) :
    count (keep a (firstHits l h) x) a = h := by
  exact Eq.trans (show count (keep a (firstHits l h) x) a = hits (firstHits l h) by
    unfold count hits
    congr 1
    ext i
    cases hi : firstHits l h i <;> simp [keep,hi,hx i]) (hits_first hh)

omit [Nontrivial A] [Fintype A] in
theorem chain_rival (x : Sample A l) (hb : a ≠ b) {h j : ℕ} (h₀ : h ≤ j) :
    count (keep a (firstHits l j) x) b ≤ count (keep a (firstHits l h) x) b := by
  apply card_le_card
  intro i hi
  simp only [mem_filter,mem_univ,true_and,keep,firstHits,decide_eq_true_eq] at hi ⊢
  split_ifs at * <;> first | exact hi | omega | contradiction

omit [Nontrivial A] in
theorem unique_event {x : Sample A l} (hx : ∀ i, x i ≠ a) {k h j : ℕ}
    (hh : h ≤ l) (hj : j ≤ l) (h₀ : h ≤ j)
    (he : rivalEvent a k (count (keep a (firstHits l h) x)))
    (hf : rivalEvent a k (count (keep a (firstHits l j) x))) : h = j := by
  obtain ⟨b,_,hb,hb'⟩ := he
  obtain ⟨c,hac,_,hc'⟩ := hf
  rw [chain_hit hx hh] at hb'
  rw [chain_hit hx hj] at hc'
  have hv := (chain_rival x hac h₀).trans ((best_iff _ _).mp hb c)
  omega

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.unique_event

