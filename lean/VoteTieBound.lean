import VoteFlow
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

variable {i a j : A} {x : Sample A n}

theorem active (hji : j ≠ i) (h : harm x j i ≠ 0) : i ∈ winners x := by
  by_contra hx
  have ht := other_vote x hji.symm
  rw [loser_zero hx] at ht
  exact h (sub_eq_zero.mpr ((loser_zero hx).trans (ht.antisymm (Dist.nn _ _)).symm))

/-- Breaking a tie takes at least twice as much weight as joining it. -/
theorem twice (hai : a ≠ i) (hji : j ≠ i) (ha : count x a = count x i)
    (hj : count x i = count x j + 1) :
    2 * harm x j i ≤ harm x a i := by
  by_cases hx : harm x j i = 0
  · rw [hx,mul_zero]; exact sub_nonneg.mpr (other_vote x hai.symm)
  have hw := active hji hx
  have hno : i ∉ winners (addVote a x) := by
    intro h
    have hl := (win_iff _ _).mp h a
    simp [count_add,hai] at hl
    omega
  have hin : i ∈ winners (addVote j x) := by
    refine (win_iff _ _).mpr fun l => ?_
    have hc := (win_iff _ _).mp hw l
    simp only [count_add,if_neg hji]
    split <;> subst_vars <;> omega
  have hs : winners (addVote j x) ⊆ insert j (winners x) := by
    intro k hk
    by_cases e : j = k
    · exact mem_insert.mpr (Or.inl e.symm)
    have hc := (win_iff _ _).mp hk i
    simp only [count_add,if_neg hji,if_neg e] at hc
    exact mem_insert.mpr (Or.inr ((win_iff _ _).mpr (fun l =>
      ((win_iff _ _).mp hw l).trans (by omega))))
  have hv : ((winners (addVote j x)).card:ℝ) ≤ 2 * (winners x).card := by
    have h1 := (card_le_card hs).trans (card_insert_le _ _)
    have h2 := card_pos.mpr ⟨i,hw⟩
    exact_mod_cast (show (winners (addVote j x)).card ≤ 2*(winners x).card by omega)
  rw [harm,harm,loser_zero hno,sub_zero]
  simp only [plurality, if_pos hw, if_pos hin]
  have hp : 0 < ((winners x).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hw⟩)
  have hp' : 0 < ((winners (addVote j x)).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨i,hin⟩)
  field_simp
  linarith

end Votes.Phase
#print axioms Votes.Phase.twice
