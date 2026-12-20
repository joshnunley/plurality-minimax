import VoteBridgeMargin
import VoteBridgeSmall

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

def fieldEnd (m : ℕ) :=
  if m ≤ 9 then 1000000 else if m = 10 then 16000 else
  if m ≤ 14 then 9000 else if m ≤ 32 then 5000 else
  if m ≤ 63 then 49*m else if m ≤ 127 then 25*m else
  if m ≤ 511 then 16*m else 0

def marginEnd (m : ℕ) := min 90000 (fieldEnd m)

def targetAlpha (m n : ℕ) : ℝ :=
  if m ≤ 32 then alphaSmall m else wideParameter m n

theorem target_lower (m n : ℕ) : 1 ≤ targetAlpha m n := by
  unfold targetAlpha alphaSmall wideParameter
  split_ifs <;> norm_num

/-- The finite recurrence part, including the correctness of its error
enclosures. The programs alone do not justify the enclosures. -/
structure RecurrenceBounds : Prop where
  pairs : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ),
    3 ≤ Fintype.card A → 101 ≤ n → Fintype.card A ≤ n →
    n ≤ fieldEnd (Fintype.card A) → PairChecks A n
  anchor : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ),
    3 ≤ Fintype.card A → 101 ≤ n → Fintype.card A ≤ 32 →
    n ≤ marginEnd (Fintype.card A) → AnchorCheck A n (targetAlpha (Fintype.card A) n)
  caps : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ),
    33 ≤ Fintype.card A → 101 ≤ n → Fintype.card A < 2*n →
    n ≤ marginEnd (Fintype.card A) → CapCheck A n (targetAlpha (Fintype.card A) n)

/-- The analytical ranges in §§14–16. These hypotheses still need the
written estimates, including the rational bounds on their constants. -/
structure AnalyticalBounds : Prop where
  dense : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ),
    3 ≤ Fintype.card A → 101 ≤ n → Fintype.card A ≤ n →
    fieldEnd (Fintype.card A) < n → Adjacent A n
  sparse : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ),
    101 ≤ n → n < Fintype.card A → Fintype.card A < 4*n → Adjacent A n
  margin : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ),
    3 ≤ Fintype.card A → 101 ≤ n → Fintype.card A < 2*n →
    marginEnd (Fintype.card A) < n →
    MarginBound A n (targetAlpha (Fintype.card A) n)

theorem all_fields (hr : RecurrenceBounds) (ha : AnalyticalBounds)
    (hs : ∀ m, 3 ≤ m → m ≤ 32 → SmallChecks m)
    (hn : 101 ≤ n) (hm : 3 ≤ Fintype.card A) : FieldTests A n := by
  by_cases hl : 4*n < Fintype.card A
  · exact sparse_field_tests A (by omega) hl
  have hd : Adjacent A n := by
    by_cases hw : 4*n ≤ Fintype.card A
    · exact adjacent_sparse A (by omega) hw
    rcases le_or_gt (Fintype.card A) n with h|h
    · rcases le_or_gt n (fieldEnd (Fintype.card A)) with hu|hu
      · exact adjacent_pairs (by omega) (hr.pairs A n hm hn h hu)
      exact ha.dense A n hm hn h hu
    exact ha.sparse A n hn h (by omega)
  have hg : MarginBound A n (targetAlpha (Fintype.card A) n) := by
    rcases le_or_gt (2*n) (Fintype.card A) with h|h
    · rw [targetAlpha,if_neg (by omega),wideParameter,if_neg (by omega),if_pos (by omega)]
      exact margin_twice A (by omega) h (by omega)
    rcases le_or_gt n (marginEnd (Fintype.card A)) with hu|hu
    · rcases le_or_gt (Fintype.card A) 32 with hb|hb
      · exact margin_anchor (by omega) hm (zero_le_one.trans (target_lower _ _))
          (hr.anchor A n hm hn hb hu)
      exact margin_cap (by omega) (target_lower _ _) (hr.caps A n hb hn h hu)
    exact ha.margin A n hm hn h hu
  rcases le_or_gt (Fintype.card A) 32 with hb|hb
  · rw [targetAlpha,if_pos hb] at hg
    exact small_field_tests hn hm (hs _ hm hb) hd hg
  rw [targetAlpha,if_neg hb.not_ge] at hg
  exact wide_field_tests hb (by omega) hd hg

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.target_lower
#print axioms Votes.Phase.Sparse.all_fields
