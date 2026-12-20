import VoteBinaryLoss
open Finset Function
noncomputable section
namespace Votes
namespace Binary
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}
variable {a b : A}

open Ray

theorem representation (hm : Fintype.card A = 2) (h : a ≠ b) (p : Dist A) :
    p.val = lead a (p.val a - p.val b) := by
  have ht := p.total
  rw [pair_sum hm h] at ht
  funext k
  rcases either hm h k with hk|hk
  · rw [hk,(on_line hm h _).1]
    linarith
  rw [hk,(on_line hm h _).2]
  linarith

variable [Nontrivial A]

theorem trailing (hm : Fintype.card A = 2) (hn : 0 < n) (h : a ≠ b) (p : Dist A)
    (hb : p.val b ≤ p.val a) {d : ℝ} (hd : 0 ≤ d) (hc : d ≤ cutoff A n) :
    risk (P A n) p.val d b ≤ bench A d := by
  let z := p.val a - p.val b
  have hz : 0 ≤ z := sub_nonneg.mpr hb
  have hu : z ≤ 1 := (sub_le_self _ (p.nn b)).trans (dist_le_one p a)
  have ha : law (P A n) p.val a ≤ 1/2 + slope A n * z := by
    rw [representation hm h p,← on_ray a hz hu]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact linear_bound hm n hz hu
  have he : risk (P A n) p.val d b = (d-z)*law (P A n) p.val a := by
    have ht := sum_law (P A n) _ p.total
    rw [pair_sum hm h] at ht
    rw [risk,pair_sum hm h,show law (P A n) p.val b =
      1 - law (P A n) p.val a by linarith only [ht]]
    unfold z
    ring
  rw [he,bench,half hm]
  rcases le_total d z with h|h
  · linarith only [hd,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (law_nn (P A n) p a)]
  rw [cutoff,half hm,le_div_iff₀ (slope_pos hn)] at hc
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right hc hz,mul_nonneg (slope_pos (A:=A) hn).le (sq_nonneg z)]

theorem exclusion (hm : Fintype.card A = 2) (hn : 0 < n) : Exclusion A n := by
  intro d hd hc p a _ he
  obtain ⟨b,h⟩ := exists_ne a
  have hs : p.val b < p.val a :=
    lt_of_not_ge fun ht => he.not_ge (trailing hm hn h p ht hd hc)
  have hu : p.val a - p.val b ≤ 1 := (sub_le_self _ (p.nn b)).trans (dist_le_one p a)
  have hr := representation hm h.symm p
  refine ⟨_,⟨sub_pos.mpr hs,hu.lt_of_ne ?_⟩,hr⟩
  intro ht
  rw [ht] at hr
  rw [hr,formula a d zero_le_one le_rfl,trial,endpoint hn,sub_self,mul_zero,bench,half hm] at he
  linarith

theorem exact (hm : Fintype.card A = 2) (hn : 0 < n) :
    TwoRegimes A n (cutoff A n) ∧
    (∀ d : ℝ, 0 ≤ d → ∃ h ∈ Set.Icc (0:ℝ) 1,
      Value A n d (trial (P A n) d h) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, trial (P A n) d t ≤ trial (P A n) d h) ∧
    (∀ d : ℝ, 0 ≤ d → d < cutoff A n → ∃! h : ℝ,
      h ∈ Set.Ioo (0:ℝ) 1 ∧ Value A n d (trial (P A n) d h)) := by
  obtain ⟨hr,hv⟩ := decision hn (loss hm hn) (exclusion hm hn)
  exact ⟨hr,hv,fun _ => exact_below hn (loss hm hn) (exclusion hm hn)⟩

end Binary
end Votes
#print axioms Votes.Binary.exact
