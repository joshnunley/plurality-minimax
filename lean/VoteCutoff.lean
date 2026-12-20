import VoteTopRelaxed
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

open Votes.Small

/-- These three comparisons refer to the law of the shorter sample.
The second is now a two-name reversal with arbitrary outside shares. -/
structure PivotInputs (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) : Prop where
  challenger : ∀ {p q : Dist A} {i a j : A}, Raise p q i → a ≠ i → j ≠ i → a ≠ j →
    0 < p.val i → 0 < p.val j → p.val j ≤ p.val a →
    pivot p n a i * pivot q n j i ≤ pivot p n j i * pivot q n a i
  reversal : ∀ {p q : Dist A} {i j : A}, Raise p q i → j ≠ i →
    0 < p.val i → 0 < p.val j →
    pivot p n j i * pivot q n i j ≤ pivot p n i j * pivot q n j i
  incumbent : ∀ {p q : Dist A} {i a j : A}, Raise p q i → a ≠ i → j ≠ i → a ≠ j →
    0 < p.val j → p.val j ≤ p.val a → p.val a ≤ p.val i →
    pivot p n i a * pivot q n i j ≤ pivot p n i j * pivot q n i a

theorem pivot_tests (h : PivotInputs A n) : Ratios A n := by
  have hc {p q : Dist A} {i a j : A} (hu : Raise p q i) (ha : a ≠ i) (hj : j ≠ i)
      (hi : 0 < p.val i) (hp : 0 < p.val j) (hle : p.val j ≤ p.val a) :
      pivot p n a i * pivot q n j i ≤ pivot p n j i * pivot q n a i := by
    by_cases he : a = j
    · subst j; exact le_rfl
    exact h.challenger hu ha hj he hi hp hle
  refine ⟨fun hu ha hj hi hp hle => hc hu ha hj hi hp hle,?_,?_⟩
  · intro p q i a j hu ha hj hi hp hle
    rcases (loss_nn (n:=n) q hj.symm).eq_or_lt with hz|hz
    · have he : pivot q n i j ≤ 0 := by
        rcases le_total (q.val j) (q.val i) with he|he
        · exact (pivot_order q hj he).trans_eq hz.symm
        have hf := flow (n:=n) q he
        rw [←hz,mul_zero] at hf
        exact nonpos_of_mul_nonpos_right hf (hu.pos hi)
      exact (mul_nonpos_of_nonneg_of_nonpos (loss_nn p ha.symm) he).trans
        (mul_nonneg (loss_nn p hj) (loss_nn q ha.symm))
    apply le_of_mul_le_mul_left _ hz
    linarith only [mul_le_mul_of_nonneg_right (hc hu ha hj hi hp hle) (loss_nn (n:=n) q hj),
      mul_le_mul_of_nonneg_right (h.reversal hu hj hi hp) (loss_nn (n:=n) q ha.symm)]
  intro p q i a j hu ha hj hp hle hi
  by_cases he : a = j
  · subst j;exact le_rfl
  exact h.incumbent hu ha hj he hp hle hi

/-- The first part of the decision theorem only needs the pivot inputs. -/
theorem rule_first (hn : 0 < n)
    (hp : 3 ≤ Fintype.card A → 5 ≤ n → PivotInputs A (n-1))
    {d : ℝ} (hd : 0 ≤ d) (hu : d < cutoff A n) :
    Minimax (P A n) d ∧ (∀ p i, Worst (P A n) d p i → Unique p i) ∧
    ∃ g : ℝ, bench A d < g ∧ ∀ S : Rule A n, ∀ B, Bounds S d B → g ≤ B := by
  have hg := uniform_gap hn hd hu
  by_cases hs : Fintype.card A = 2 ∨ n ≤ 4
  · exact ⟨(initial hn hs).1.minimax d hd hu.le,(initial hn hs).2 d hd hu,hg⟩
  have hc : 1 < Fintype.card A := Fintype.one_lt_card
  cases n with
  | zero => omega
  | succ k =>
    have hp' : PivotInputs A k := hp (by omega) (by omega)
    exact ⟨(ratio_rule (by omega) (pivot_tests hp') hd hu).1,
      (ratio_rule (by omega) (pivot_tests hp') hd hu).2,hg⟩

/-- Conditional reduction. The two hypotheses are obligations, not imported facts. -/
theorem cutoff_from_tests (hn : 0 < n)
    (hp : 3 ≤ Fintype.card A → 5 ≤ n → PivotInputs A (n-1))
    (ht : 3 ≤ Fintype.card A → 5 ≤ n → TopAlternative A n) :
    Conclusion A n := by
  by_cases hs : Fintype.card A = 2 ∨ n ≤ 4
  · exact initial hn hs
  have hc : 1 < Fintype.card A := Fintype.one_lt_card
  cases n with
  | zero => omega
  | succ k =>
    have hp' : PivotInputs A k := hp (by omega) (by omega)
    exact sufficient (by omega) (middle (by omega) (pivot_tests hp')) (ht (by omega) (by omega))

end Votes.Phase
#print axioms Votes.Phase.initial
#print axioms Votes.Phase.minimum
#print axioms Votes.Phase.pivot_tests
#print axioms Votes.Phase.rule_first
#print axioms Votes.Phase.cutoff_from_tests
