import VoteCollisionGain

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem gain_cap (hm : 1 ≤ m) (hy : 5/4 ≤ (m:ℝ)*(m-1)*x)
    (hl : m = 3 → (m:ℝ)*(m-1)*x ≤ 12/5)
    (hu : m = 4 → (m:ℝ)*(m-1)*x ≤ 5/2)
    (hh : m ≠ 3 → m ≠ 4 → (m:ℝ)*(m-1)*x ≤ 25/12) :
    2/5 ≤ estimate m x := by
  by_cases h₃ : m = 3
  · have h := hl h₃
    subst m
    norm_num [estimate] at hy h ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h),h,hy]
  by_cases h₄ : m = 4
  · have h := hu h₄
    subst m
    norm_num [estimate] at hy h ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h),h,hy]
  let y := (m:ℝ)*(m-1)*x
  have h : y ≤ 25/12 := hh h₃ h₄
  have hg : 2/5 ≤ y/2-7/50*y^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h),h,hy]
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have ha : (2*(m:ℝ)-7)/12 ≤ 3/200*(m:ℝ)*(m-1) := by
    linarith only [sq_nonneg (18*(m:ℝ)-109)]
  have hz : 0 ≤ (m:ℝ)*(m-1)*x^2 := by have := sub_nonneg.mpr hm';positivity
  unfold estimate
  unfold y at hg
  linarith only [hg,mul_le_mul_of_nonneg_right ha hz]

theorem linear_boot (ha : Leads p a) (hd : 5/7 ≤ d)
    (he : bench A d < risk (P A n) p.val d a)
    (hu : m+1 ≤ n) : (m:ℝ)*((m:ℝ)-1)*p.val a < 5/4 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases hz : m = 0
    · subst m;norm_num
    have hp : 0 ≤ d := by linarith
    have hs := linear_price ha hp he (Nat.succ_pos m) hu
    have h₀ := ih (by omega)
    by_contra! h
    have hx : 2/5 ≤ estimate (m+1:ℕ) (p.val a) := by
      apply gain_cap (Nat.succ_pos m) h
      · intro hl
        have heq : m = 2 := by omega
        subst m
        have h₂ := linear_price ha hp he (by decide : 1 ≤ 2) (by omega)
        norm_num [estimate] at h₂ ⊢
        linarith only [mul_le_mul_of_nonneg_right hd (add_nonneg zero_le_one (p.nn a)),h₂]
      · intro hl
        have heq : m = 3 := by omega
        subst m
        norm_num at h₀ ⊢
        linarith only [h₀]
      intro h₁ h₂
      rw [Nat.cast_succ,add_sub_cancel_right]
      by_cases hh : m = 1
      · subst m
        norm_num
        linarith only [dist_le_one p a]
      have hm : 4 ≤ (m:ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
      have ht : ((m:ℝ)+1)*m ≤ (5/3)*(m:ℝ)*(m-1) := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right ht (p.nn a),h₀]
    linarith only [hs,hd,mul_le_mul_of_nonneg_left hx hp]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.linear_boot

