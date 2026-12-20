import VoteFieldGap

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


omit [Nontrivial A] in
theorem gap_at_first (x : Sample A n) (hi : count x i = peak x) :
    topGap x = (peak x:ℝ) - oppMax i (count x) := by
  rw [topGap,sum_eq_single i]
  · intro j _ hj
    have he : count x i ≤ oppMax j (count x) :=
      le_sup (mem_erase.mpr ⟨hj.symm,mem_univ _⟩)
    rw [le_antisymm (opp_le j x) (hi.symm.trans_le he),sub_self]
  exact fun h => (h (mem_univ _)).elim

/-- The sum of the two largest counts is the greatest sum over pairs
of distinct names. -/
theorem gap_pair_le (x : Sample A n) (hij : i ≠ j) :
    (count x i:ℝ) + count x j ≤ 2 * peak x - topGap x := by
  obtain ⟨a,ha⟩ := has_winner x
  rw [gap_at_first x (mem_filter.mp ha).2]
  by_cases h : i = a
  · subst i
    have hh : count x j ≤ oppMax a (count x) := le_sup (mem_erase.mpr ⟨hij.symm,mem_univ _⟩)
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr hh, Nat.cast_le (α:=ℝ) |>.mpr (count_le x a)]
  have hh : count x i ≤ oppMax a (count x) := le_sup (mem_erase.mpr ⟨h,mem_univ _⟩)
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr hh, Nat.cast_le (α:=ℝ) |>.mpr (count_le x j)]

theorem gap_pair_attain (x : Sample A n) :
    ∃ i j : A, i ≠ j ∧ (count x i:ℝ) + count x j = 2 * peak x - topGap x := by
  obtain ⟨i,hi⟩ := has_winner x
  obtain ⟨k,hk⟩ := exists_ne i
  have hn : (univ.erase i).Nonempty := ⟨k,mem_erase.mpr ⟨hk,mem_univ _⟩⟩
  obtain ⟨j,hj,he⟩ := exists_mem_eq_sup _ hn (count x)
  refine ⟨i,j,(mem_erase.mp hj).1.symm,?_⟩
  rw [gap_at_first x (mem_filter.mp hi).2,oppMax,he,(mem_filter.mp hi).2]
  ring

omit [Nontrivial A] [Fintype A] in
theorem drop_count_sum (x : Sample A (n+1)) (i : A) :
    ∑ k : Fin (n+1), (count (dropOne k x) i:ℝ) = n * (count x i:ℝ) := by
  have h (k : Fin (n+1)) : (count (dropOne k x) i:ℝ) =
      (count x i:ℝ) - (if x k = i then 1 else 0) := by
    rw [drop_count k x i,Nat.cast_add,apply_ite Nat.cast,Nat.cast_zero,Nat.cast_one]
    ring
  simp_rw [h]
  rw [sum_sub_distrib,←cast_count,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  ring

theorem drop_pair_sum (x : Sample A (n+1)) :
    (n:ℝ) * (2 * peak x - topGap x) ≤
      ∑ k : Fin (n+1), (2 * (peak (dropOne k x):ℝ) - topGap (dropOne k x)) := by
  obtain ⟨i,j,hij,he⟩ := gap_pair_attain x
  rw [←he,mul_add,←drop_count_sum x i,←drop_count_sum x j,←sum_add_distrib]
  exact sum_le_sum fun k _ => gap_pair_le _ hij

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.gap_pair_le
#print axioms Votes.Phase.Sparse.gap_pair_attain
#print axioms Votes.Phase.Sparse.drop_pair_sum

