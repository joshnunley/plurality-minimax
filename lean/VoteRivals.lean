import VoteMax
import VoteNoise

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

variable [Nonempty A]

omit [Nonempty A] in
theorem positive_peak (hn : 0 < n) (x : Sample A n) : 0 < peak x := by
  let k : Fin n := ⟨0, hn⟩
  have he : 0 < count x (x k) :=
    card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  exact he.trans_le (count_le x _)

/-- An inactive name never wins, since the sample is nonempty. -/
theorem inactive (hn : 0 < n) (p : Dist A) {j : A} (hj : p.val j = 0) :
    law (plurality (n := n)) p.val j = 0 := by
  refine sum_eq_zero fun x _ => ?_
  by_cases h : (plurality x).val j = 0
  · simp [h]
  have hc : 0 < count x j := (plurality_top x j h).symm ▸ positive_peak hn x
  obtain ⟨k, hk⟩ := card_pos.mp hc
  have hz : mass p.val x = 0 := by
    apply prod_eq_zero (mem_univ k)
    rw [(mem_filter.mp hk).2, hj]
  rw [hz, zero_mul]

/-- One distinguished share, with every other active name at a common
baseline. This parametrization allows the endpoint h=1. -/
structure EqualRivals (p : Dist A) (i : A) (h y : ℝ) : Prop where
  margin : 0 ≤ h
  base : 0 ≤ y
  leader : p.val i = y + h
  rivals : ∀ j, j ≠ i → p.val j = y ∨ p.val j = 0

omit [DecidableEq A] [Nonempty A] in
theorem equal_leads {p : Dist A} {i : A} {h y : ℝ} (he : EqualRivals p i h y) :
    Leads p i := by
  intro j
  by_cases hj : j = i
  · subst j; exact le_rfl
  rcases he.rivals j hj with heq|heq
  · rw [heq, he.leader]; exact le_add_of_nonneg_right he.margin
  · rw [heq]; exact p.nn i

theorem equal_risk (hn : 0 < n) {p : Dist A} {i : A} {h y : ℝ}
    (he : EqualRivals p i h y) (d : ℝ) :
    risk (plurality (n := n)) p.val d i =
      (d + h) * (1 - law (plurality (n := n)) p.val i) := by
  let R := plurality (A := A) (n := n)
  have hj (j : A) : p.val j * law R p.val j =
      y * law R p.val j + if j = i then h * law R p.val i else 0 := by
    by_cases ha : j = i
    · subst j; rw [if_pos rfl, he.leader, add_mul]
    rw [if_neg ha, add_zero]
    rcases he.rivals j ha with hx|hx
    · rw [hx]
    · have ht : law R p.val j = 0 := inactive hn p hx
      rw [ht, mul_zero, mul_zero]
  have ht : ∑ j, p.val j * law R p.val j = y + h * law R p.val i := by
    simp only [hj, sum_add_distrib, ← mul_sum, sum_law R _ p.total, mul_one,
      sum_ite_eq', mem_univ, if_true]
  unfold R at ht
  unfold risk
  rw [ht, he.leader]
  ring

/-- Each expression in the proposed value formula is a lower bound,
independently of whether the equal-rivals conjecture is true. -/
theorem equal_bound (hn : 0 < n) {d B : ℝ} (hd : 0 ≤ d) {S : Rule A n}
    (hb : Bounds S d B) {p : Dist A} {i : A} {h y : ℝ} (he : EqualRivals p i h y) :
    (d + h) * (1 - law (plurality (n := n)) p.val i) ≤ B := by
  rw [← equal_risk hn he]
  exact lead_bound hd hb p i (equal_leads he)

def Value (A : Type) [Fintype A] (n : ℕ) (d B : ℝ) :=
  (∃ R : Rule A n, Bounds R d B) ∧ ∀ (S : Rule A n) (C : ℝ), Bounds S d C → B ≤ C

theorem exact_value_of_equal (hn : 0 < n) {p : Dist A} {i : A} {h y d : ℝ}
    (hd : 0 ≤ d) (he : EqualRivals p i h y)
    (hw : Worst (plurality (n := n)) d p i) :
    Value A n d ((d + h) * (1 - law (plurality (n := n)) p.val i)) := by
  refine ⟨⟨plurality, ?_⟩, fun _ _ hb => equal_bound hn hd hb he⟩
  rw [← equal_risk hn he]
  exact hw

end Votes

#print axioms Votes.equal_bound
#print axioms Votes.exact_value_of_equal
