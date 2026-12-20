import VoteRunnerLosing

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

/-- The gap between the highest and second highest counts.
At a tie every term vanishes. -/
def topGap (x : Sample A n) :=
  ∑ i, ((peak x:ℝ) - oppMax i (count x))

omit [Nontrivial A] in
theorem opp_le (e : A) (x : Sample A n) : oppMax e (count x) ≤ peak x :=
  Finset.sup_le fun i _ => count_le x i

omit [Nontrivial A] in
theorem topGap_nn (x : Sample A n) : 0 ≤ topGap x :=
  sum_nonneg fun i _ => sub_nonneg.mpr (Nat.cast_le.mpr (opp_le i x))

theorem gap_single (x : Sample A n) (i : A) :
    ((peak x:ℝ) - oppMax i (count x)) * (plurality x).val i =
    (peak x:ℝ) - oppMax i (count x) := by
  rcases (opp_le i x).eq_or_lt with hi|hi
  · simp [hi]
  have hw (j : A) (hj : j ∈ winners x) : j=i := by
    by_contra hn
    have hc : count x j ≤ oppMax i (count x) :=
      le_sup (mem_erase.mpr ⟨hn,mem_univ _⟩)
    exact hi.not_ge (((mem_filter.mp hj).2.symm).trans_le hc)
  obtain ⟨j,hj⟩ := has_winner x
  have he : winners x = {i} :=
    eq_singleton_iff_unique_mem.mpr ⟨hw j hj ▸ hj,hw⟩
  simp [plurality,he]

theorem opp_total (x : Sample A n) :
    ∑ i, oppWord i x = size A*peak x - n - (size A-1)*topGap x := by
  have hh (i : A) : oppWord i x =
      (size A*peak x - n) * (plurality x).val i -
      (size A-1) * ((peak x:ℝ)-oppMax i (count x)) := by
    rw [←gap_single x i,oppWord]
    by_cases hi : (plurality x).val i = 0
    · simp [hi]
    rw [plurality_top x i hi]
    ring
  simp_rw [hh]
  rw [sum_sub_distrib,←mul_sum,←mul_sum,Dist.total,mul_one,topGap]

theorem opp_all (e : A) (n : ℕ) :
    size A * whole n (rivalExcess e n) =
    (∑ x : Sample A n, (size A*peak x - n)) - (size A-1)*∑ x : Sample A n, topGap x := by
  have hu (i : A) : (∑ x : Sample A n, oppWord i x) = whole n (rivalExcess e n) := by
    rw [opp_whole]
    let π := Equiv.swap i e
    have hh : π i = e := Equiv.swap_apply_left _ _
    refine Fintype.sum_equiv (label π) _ _ fun x => ?_
    rw [←hh,oppWord,oppWord,opp_perm,count_label,plurality_label]
  have h := sum_congr (s₁:=univ) rfl (fun i _ => hu i)
  rw [sum_const,card_univ,nsmul_eq_mul,←size,sum_comm] at h
  rw [←h]
  simp_rw [opp_total]
  rw [sum_sub_distrib,←mul_sum]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.topGap_nn
#print axioms Votes.Phase.Sparse.gap_single
#print axioms Votes.Phase.Sparse.opp_all

