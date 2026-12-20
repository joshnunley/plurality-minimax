import VoteMiddle

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

/-- (A) after clearing the conditional probability and writing c for
the cutoff (the reciprocal of the slope in the appendix). -/
def SmallWin (R : Rule A n) (c : ℝ) :=
  ∀ (p : Dist A) (i : A), law R p.val i ≤ u A →
    (1 - u A) * (p.val i - welfare R p) ≤
      c * (law R p.val i - u A) * (1 - law R p.val i)

/-- (H), with no division by the probability of a loss. -/
def Hazard (R : Rule A n) (c : ℝ) :=
  ∀ (p : Dist A) (i : A), Leads p i → 0 < p.val i → p.val i < 1 →
    1 - law R p.val i ≤ c * change R p (toward p i) i

variable [Nonempty A]

theorem smaller (hn : 0 < n) {p : Dist A} {i : A}
    (hw : welfare (plurality (n := n)) p < p.val i) :
    ∃ j, 0 < p.val j ∧ p.val j < p.val i := by
  let R := plurality (A := A) (n := n)
  by_contra! he
  apply hw.not_ge
  calc
    _ = ∑ j, p.val i * law R p.val j := by rw [← mul_sum, sum_law R _ p.total, mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      rcases (p.nn j).eq_or_lt with hj|hj
      · have hz : law R p.val j = 0 := inactive hn p hj.symm
        change p.val i * law R p.val j ≤ p.val j * law R p.val j
        rw [hz, mul_zero, mul_zero]
      exact mul_le_mul_of_nonneg_right (he j hj) (law_nn R p j)

omit [DecidableEq A] [Nonempty A] in
theorem below_one {p : Dist A} {i j : A}
    (hj : 0 < p.val j) (hi : p.val j < p.val i) : p.val i < 1 := by
  classical
  have hji : j ≠ i := fun h => hi.ne (congrArg p.val h)
  have h : ∑ k ∈ ({j,i} : Finset A), p.val k ≤ ∑ k, p.val k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => p.nn k
  rw [sum_insert (by simpa using hji : j ∉ ({i} : Finset A)), sum_singleton, p.total] at h
  linarith

theorem must_lead (hn : 0 < n) (ht : TransferSigns (plurality (n := n) (A := A)))
    (hm : MiddleTest (plurality (n := n) (A := A)))
    {d : ℝ} {p : Dist A} {i : A} (hw : Worst (plurality (n := n)) d p i)
    (he : welfare (plurality (n := n)) p < p.val i) : Leads p i := by
  obtain ⟨h, hh, hs⟩ := smaller hn he
  obtain ⟨a, _, ha⟩ := univ.exists_max_image p.val univ_nonempty
  have hl : Leads p a := fun j => ha j (mem_univ j)
  intro j
  by_contra! hj
  exact middle_excluded ht hm hl (hj.trans_le (hl j)) hh hs hw

variable [Nontrivial A]

omit [DecidableEq A] [Nonempty A] in
theorem positive_excess {R : Rule A n} {c d : ℝ} (hd : 0 ≤ d) (hc : d ≤ c)
    (hA : SmallWin R c) {p : Dist A} {i : A} (he : bench A d < risk R p.val d i) :
    welfare R p < p.val i := by
  rw [← sub_pos, excess] at he
  rcases le_or_gt (law R p.val i) (u A) with hq|hq
  · have hm : 0 < 1 - u A := sub_pos.mpr (u_lt_one A)
    have hn := sub_nonpos.mpr hq
    have hs : c * (law R p.val i - u A) * (1 - law R p.val i) ≤
        d * (law R p.val i - u A) * (1 - u A) :=
      (mul_le_mul_of_nonpos_left (sub_le_sub le_rfl hq)
        (mul_nonpos_of_nonneg_of_nonpos (hd.trans hc) hn)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_right hc hn) hm.le)
    exfalso
    linarith only [mul_pos hm he, (hA p i hq).trans hs]
  · linarith only [he, mul_nonneg hd (sub_nonneg.mpr hq.le)]

/-- Reduction of the complete minimax theorem to the analytic and finite
tests. The small-win inequality is needed only for selection
probabilities at or below uniform. -/
theorem hazard_certificate (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (ht : TransferSigns (plurality (n := n) (A := A)))
    (hm : MiddleTest (plurality (n := n) (A := A)))
    (hA : SmallWin (plurality (n := n) (A := A)) c)
    (hH : Hazard (plurality (n := n) (A := A)) c) : TwoRegimes A n c := by
  apply assemble hn
  · obtain ⟨p, i, hw⟩ := worst_exists (plurality (n := n) (A := A)) c
    intro q j
    refine (hw q j).trans ?_
    by_contra! he
    have hp := positive_excess hc.le le_rfl hA he
    have hl := must_lead hn ht hm hw hp
    obtain ⟨k, hk, hs⟩ := smaller hn hp
    exact (leading_necessary ht hw hl (hk.trans hs) hp).not_ge
      (hH p i hl (hk.trans hs) (below_one hk hs))
  · intro d hd hdc
    exact minimax_of_exclusion hd fun _ _ hw he =>
      must_lead hn ht hm hw (positive_excess hd hdc hA he)

end Votes

#print axioms Votes.must_lead
#print axioms Votes.hazard_certificate
