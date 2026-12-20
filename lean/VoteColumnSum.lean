import VoteColumns
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

open Votes.Small
variable {i a : A} {s : Finset A} {p : Dist A} {x : Sample A n}

theorem harm_total (hn : 0 < n) (hp : OnFace s p) (hx : mass p.val x ≠ 0) (hi : i ∈ s) :
    ∑ j ∈ s, harm x i j = 0 := by
  have h : ∑ j, harm x i j = 0 := by
    simp only [harm,sum_sub_distrib,Dist.total,sub_self]
  · refine (sum_subset (subset_univ s) ?_).trans h
    intro j _ hj
    have hji : j ≠ i := fun e => hj (e.symm ▸ hi)
    by_contra hh
    have hw : j ∈ winners x := by
      by_contra hm
      have ht := other_vote x hji
      rw [loser_zero hm] at ht
      exact hh (sub_eq_zero.mpr ((loser_zero hm).trans (ht.antisymm (Dist.nn _ _)).symm))
    have hjp : 0 < count x j := by rw [(mem_filter.mp hw).2]; exact positive_peak hn x
    obtain ⟨k,hk⟩ := card_pos.mp hjp
    apply hx
    apply prod_eq_zero (mem_univ k)
    rw [(mem_filter.mp hk).2,hp j hj]

theorem columns_sum (hn : 0 < n) (hp : OnFace s p) (hi : i ∈ s) (hia : i ≠ a) :
    ∑ j ∈ s, ∑ x : Sample A n, column p i a j x =
      p.val i * ∑ x : Sample A n, statistic p s i a x := by
  simp_rw [column_total p hia]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : mass p.val x = 0
  · simp [hx,statistic]
  rw [←mul_sum,sum_sub_distrib,sum_add_distrib,harm_total hn hp hx hi,
    add_zero,sum_const,nsmul_eq_mul]
  have he : ballot n i (flatten s a) x =
      (s.card:ℝ) * harm x a i - ∑ j ∈ s, harm x j i := by
    unfold ballot
    simp only [flatten,harm,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,
      sum_const,nsmul_eq_mul,pure,mul_ite]
    simp
    ring
  rw [statistic,he];ring

end Votes.Phase
#print axioms Votes.Phase.columns_sum
