import VoteFieldTieCost

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


/-- If there is no runner-up with a positive count then all ballots
agree. This gives a useful bound even when the field is arbitrarily large. -/
theorem field_second_point (hn : 20 ≤ n) (x : Sample A n) :
    1 + 19/20 * topGap x ≤ (peak x:ℝ) := by
  obtain ⟨i,hi⟩ := has_winner x
  have he := (mem_filter.mp hi).2
  rcases Nat.eq_zero_or_pos (oppMax i (count x)) with hz|hp
  · have hs : ∑ j ∈ univ.erase i, (count x j:ℝ) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hj' : count x j ≤ oppMax i (count x) := le_sup hj
      simp [Nat.eq_zero_of_le_zero (hj'.trans_eq hz)]
    rw [reg_sum,count_total,he] at hs
    rw [gap_at_first x he,hz,Nat.cast_zero]
    linarith only [hs,show (20:ℝ) ≤ n by exact_mod_cast hn]
  rw [gap_at_first x he]
  have hh : (1:ℝ) ≤ oppMax i (count x) := by exact_mod_cast hp
  linarith only [hh,Nat.cast_le (α:=ℝ) |>.mpr (opp_le i x)]

theorem field_second (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (hn : 20 ≤ n) :
    1 + 19/20 * gapMean A n ≤ maxMean (uniform A) n := by
  have h := avg_le (uniform A) (field_second_point hn)
  rw [add_avg,const_avg,mul_avg] at h
  exact h

theorem margin_sparse_ratio (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hn : 20 ≤ n) (hm : 4*n ≤ Fintype.card A) :
    14 * gapMean A n ≤ 9 * slope A n := by
  have he : slope A n = maxMean (uniform A) n - n*u A := rfl
  have hu : (4:ℝ)*n ≤ size A := by unfold size;exact_mod_cast hm
  have ht := (mul_le_mul_of_nonneg_right hu (u_pos A).le).trans_eq (size_u A)
  have h := field_second A hn
  by_cases hs : 3/2 ≤ slope A n
  · have hg := gap_nn A n
    have hg' : gapMean A n ≤ 7/6 := by
      by_contra! hq
      have hp : 0 ≤ slope A n - 3/2 := sub_nonneg.mpr hs
      linarith only [margin_simple A (by omega : 0 < n), he, ht,
        mul_nonneg (u_pos A).le hg, mul_pos (by norm_num : (0:ℝ) < 3/2) (sub_pos.mpr hq),
        mul_nonneg hp (sub_nonneg.mpr hq.le),hp]
    linarith only [h,he,ht,hg']
  linarith only [h,he,ht,hs]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.field_second
#print axioms Votes.Phase.Sparse.margin_sparse_ratio

