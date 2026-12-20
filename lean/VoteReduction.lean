import VotePivots
import VoteStrict
import VoteHazard

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

variable [Nonempty A]

/-- Condition (C) for n+1 total ballots. The pivot uses n unmarked ballots. -/
def CrossTest (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :=
  ∀ (p : Dist A) (a i j : A), Leads p a → i ≠ a → j ≠ i → j ≠ a →
    law (plurality (n := n+1)) p.val j * pivot p n a i ≤
      law (plurality (n := n+1)) p.val a * pivot p n i j

theorem all_cross (h : CrossTest A n) {p : Dist A} {a i : A}
    (ha : Leads p a) (hia : i ≠ a) (j : A) (hj : j ≠ i) :
    law (plurality (n := n+1)) p.val j * pivot p n a i ≤
      law (plurality (n := n+1)) p.val a * pivot p n i j := by
  by_cases hja : j = a
  · subst j
    exact mul_le_mul_of_nonneg_left (pivot_order p hia (ha i)) (law_nn _ _ _)
  exact h p a i j ha hia hj hja

theorem aggregate (h : CrossTest A n) {p : Dist A} {a i : A}
    (ha : Leads p a) (hia : i ≠ a) :
    (1 - law (plurality (n := n+1)) p.val i) * pivot p n a i ≤
      law (plurality (n := n+1)) p.val a * (-pivot p n i i) := by
  let R := plurality (A := A) (n := n+1)
  have hs := sum_le_sum (s := univ.erase i)
    (fun j hj => all_cross h ha hia j (mem_erase.mp hj).1)
  have h₁ : ∑ j ∈ univ.erase i, law R p.val j = 1 - law R p.val i := by
    rw [eq_sub_iff_add_eq, sum_erase_add _ _ (mem_univ i)]
    exact sum_law _ _ p.total
  have h₂ : ∑ j ∈ univ.erase i, pivot p n i j = -pivot p n i i := by
    rw [eq_neg_iff_add_eq_zero, sum_erase_add _ _ (mem_univ i), pivot_total]
  unfold R at h₁
  rwa [← sum_mul, ← mul_sum, h₁, h₂] at hs

theorem middle_algebra {qa qi qh u v g s : ℝ}
    (ha : 0 < qa) (hi : qi ≤ 1) (hh : qh ≤ qa) (hs : 0 ≤ s)
    (hx : (1 - qi) * u ≤ qa * g) (hy : qh * u ≤ qa * v) :
    -(s * (v - u)) * (1 - qi + qh) ≤ s * (v - -g) * (qa - qh) := by
  apply le_of_mul_le_mul_left _ ha
  have h₁ := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hx)
  have h₂ := mul_nonneg (show 0 ≤ 1 - qi + qa by linarith) (sub_nonneg.mpr hy)
  linarith only [mul_nonneg hs (add_nonneg h₁ h₂)]

theorem cross_to_middle (h : CrossTest A n) :
    MiddleTest (plurality (n := n+1) (A := A)) := by
  intro p a i b ha hia _ hb _
  let R := plurality (A := A) (n := n+1)
  have hbi : b ≠ i := fun he => hb.ne (congrArg p.val he)
  have hq : 0 < law R p.val a := by
    by_contra! hn
    have ht : ∑ j, law R p.val j ≤ 0 :=
      sum_nonpos fun j _ => (win_mono p (ha j)).trans hn
    rw [sum_law _ _ p.total] at ht
    exact one_pos.not_ge ht
  have hu : law R p.val i ≤ 1 := dist_le_one
    ⟨_, law_nn R p, sum_law R _ p.total⟩ i
  have hv : law R p.val b * pivot p n a i ≤ law R p.val a * pivot p n b i :=
    (all_cross h ha hia b hbi).trans
      (mul_le_mul_of_nonneg_left (pivot_order p hbi hb.le) hq.le)
  have hm := middle_algebra hq hu (win_mono p (ha b))
    (show 0 ≤ (n+1 : ℝ) by positivity) (aggregate h ha hia) hv
  rw [pivot_change, pivot_change]
  rwa [neg_neg] at hm

/-- The three explicit tests suffice for the complete rule and cutoff
theorem. The input claims concern only the stated inequalities on a single
simplex. The number m of candidates is unrestricted. -/
theorem finite_reduction [Nontrivial A] {c : ℝ} (hc : 0 < c)
    (hC : CrossTest A n)
    (hA : SmallWin (plurality (n := n + 1) (A := A)) c)
    (hH : Hazard (plurality (n := n + 1) (A := A)) c) :
    TwoRegimes A (n + 1) c :=
  hazard_certificate (Nat.succ_pos _) hc (transfers (Nat.succ_pos _))
    (cross_to_middle hC) hA hH

end Votes

#print axioms Votes.cross_to_middle
#print axioms Votes.finite_reduction

