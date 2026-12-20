import VoteSparseVariation

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

omit [Nontrivial A] in
theorem all_tied {x : Sample A n} (h : peak x = 1) :
    ((winners x).card:ℝ) = n := by
  have he (j : A) : (count x j:ℝ) = if j ∈ winners x then 1 else 0 := by
    have hl := count_le x j
    by_cases hj : j ∈ winners x
    · rw [if_pos hj,(mem_filter.mp hj).2,h,Nat.cast_one]
    rw [if_neg hj]
    have hw : count x j ≠ peak x := fun hx => hj (mem_filter.mpr ⟨mem_univ _,hx⟩)
    exact Nat.cast_eq_zero.mpr (by omega)
  have hc := count_total x
  simp_rw [he] at hc
  simpa using hc

theorem tied_win {x : Sample A n} (h : peak x = 1) (hc : count x i = 1) :
    (plurality x).val i = (n:ℝ)⁻¹ := by
  have hi : i ∈ winners x := mem_filter.mpr ⟨mem_univ _,hc.trans h.symm⟩
  simp only [plurality,if_pos hi,all_tied h]

omit [Nontrivial A] in
theorem fresh {x : Sample A n} (h : peak x ≤ 1) (hi : count x i = 0) :
    peak (addVote i x) = 1 := by
  apply le_antisymm _ (positive_peak (Nat.succ_pos n) _)
  exact Finset.sup_le_iff.mpr fun j _ => by
    rw [count_add]
    by_cases hj : i = j
    · subst j; simp [hi]
    rw [if_neg hj,zero_add]
    exact (count_le x j).trans h

omit [Nontrivial A] in
theorem repeated {x : Sample A n} (h : peak x = 1) (hi : count x i = 1) :
    winners (addVote i x) = {i} := by
  apply exact_winners _ _ 2 (singleton_nonempty i)
  · intro j hj
    rw [mem_singleton.mp hj,count_add,hi]
    simp
  intro j hj
  have hij : i ≠ j := Ne.symm (by simpa using hj)
  rw [count_add,if_neg hij,zero_add]
  exact (count_le x j).trans_lt (by omega)

theorem gain_distinct {x : Sample A n} (h : peak x = 1) (hne : j ≠ k) :
    1 ≤ ((n:ℝ)+1)*((plurality (addVote j x)).val j - (plurality (addVote k x)).val j) := by
  have hj := (count_le x j).trans_eq h
  have hk := (count_le x k).trans_eq h
  have hz : 0 < n := by
    have hc : peak x ≤ n := Finset.sup_le_iff.mpr fun i _ =>
      (card_filter_le _ _).trans_eq (by simp)
    omega
  have hs (i : A) : count x i = 1 → ∀ l, (plurality (addVote i x)).val l = (pure i).val l :=
    fun hi => singleton_winner _ _ (repeated h hi)
  have h₀ (i l : A) (hi : count x i = 0) (hl : count (addVote i x) l = 1) :
      (plurality (addVote i x)).val l = ((n:ℝ)+1)⁻¹ := by
    rw [tied_win (fresh h.le hi) hl,Nat.cast_succ]
  have ht := mul_inv_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast hz
  rcases (show count x j = 0 ∨ count x j = 1 by omega) with h₁|h₁
  · have hnz : j ∉ winners (addVote k x) := by
      intro hu
      have hl := (mem_filter.mp hu).2
      rw [count_add,if_neg hne.symm,h₁] at hl
      have hpl := positive_peak (Nat.succ_pos n) (addVote k x)
      omega
    rw [h₀ j j h₁ (by simp [count_add,h₁]),loser_zero hnz,sub_zero,ht]
  rw [hs _ h₁]
  rcases (show count x k = 0 ∨ count x k = 1 by omega) with h₂|h₂
  · rw [h₀ k j h₂ (by simp [count_add,hne.symm,h₁])]
    simp only [pure,if_true]
    linarith only [ht,hn]
  rw [hs _ h₂]
  simp [pure,hne.symm]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.gain_distinct

