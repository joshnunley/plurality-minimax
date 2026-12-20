import VoteShortDecision
import VoteSampleScale
import VoteResponse
import VoteTiny
import VoteVariance
open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [Nontrivial A] {n : ℕ}
theorem all_unseen {R : Rule A n} {p q : Dist A} {i : A} {d : ℝ}
    (hd : 0 < d) (he : bench A d < risk R p.val d i)
    (h : risk R p.val d i ≤ regret R p q d i) : q.val i = 1 := by
  have hx : d * q.val i * law R p.val i ≤ ∑ j, d * q.val j * law R p.val j :=
    single_le_sum (f := fun j => d * q.val j * law R p.val j)
      (fun j _ => mul_nonneg (mul_nonneg hd.le (q.nn _)) (law_nn _ _ _)) (mem_univ i)
  have hl : law R p.val i < 1 := by
    by_contra! hi
    have hg : p.val i * law R p.val i ≤ ∑ j, p.val j * law R p.val j :=
      single_le_sum (f := fun j => p.val j * law R p.val j)
        (fun j _ => mul_nonneg (p.nn _) (law_nn _ _ _)) (mem_univ i)
    unfold bench risk at he
    linarith only [he, hg, mul_nonneg (p.nn i) (sub_nonneg.mpr hi),
      mul_nonneg hd.le (sub_nonneg.mpr hi), mul_pos hd (sub_pos.mpr (u_lt_one A))]
  apply (dist_le_one q i).eq_of_not_lt
  intro hq
  simp only [regret, add_mul, sum_add_distrib, risk] at h
  linarith only [h, hx, mul_pos (mul_pos hd (sub_pos.mpr hq)) (sub_pos.mpr hl)]

end Votes
#print axioms Votes.all_unseen
#print axioms Votes.Rival.exact
#print axioms Votes.Poll.scale_guarantee
#print axioms Votes.field_optimal
#print axioms Votes.short_value
#print axioms Votes.uniform_gap
#print axioms Votes.rigidity
