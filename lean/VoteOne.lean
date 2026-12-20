import VoteTable

open Finset Function
noncomputable section
namespace Votes.Caps

theorem mix_low {a b c t : ℝ} (hab : a ≤ b) (hac : a ≤ c) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a ≤ b*t + c*(1-t) := by
  linarith only [mul_le_mul_of_nonneg_right hab ht.1,
    mul_le_mul_of_nonneg_right hac (sub_nonneg.mpr ht.2)]

theorem mix_high {a b c t : ℝ} (hba : b ≤ a) (hca : c ≤ a) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    b*t + c*(1-t) ≤ a := by
  linarith only [mul_le_mul_of_nonneg_right hba ht.1,
    mul_le_mul_of_nonneg_right hca (sub_nonneg.mpr ht.2)]

variable {k l r : ℕ} {s t : ℝ} {R : Row}
theorem tab_one (hkl : k < l) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hr : 1 ≤ r) (h : Packed R (1+(r+1))) :
    tab k l s t R (r+1) 1 ≤ tab k l s t R 1 (r+1) := by
  have h₁ := fall_dominant hkl r
  have h₂ := fall_large hkl.le hr
  have h₃ := fall_small hkl.le r
  have h₀ : (l:ℝ) * fall k (r+1) ≤ (k:ℝ) * fall l (r+1) := by
    linarith only [mul_le_mul_of_nonneg_left (fall_small (le_refl k) r) (Nat.cast_nonneg (α:=ℝ) l),
      mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) k)]
  have p₀ := mul_le_mul h₀ (h.up (u:=1) (v:=r+1) (by omega) (by omega))
    (h.nn _) (mul_nonneg (Nat.cast_nonneg _) (fall_nn _ _))
  have p₁ := mix_low (mul_le_mul h₁ (h.up (u:=2) (v:=(r:ℤ)+1+1) (by omega) (by omega))
    (h.nn _) (fall_nn _ _)) (mul_le_mul h₂ (h.up (u:=2) (v:=r+1) (by omega) (by omega))
    (h.nn _) (mul_nonneg (Nat.cast_nonneg _) (fall_nn _ _))) ht
  have p₂ := mix_high (mul_le_mul (h₃.trans h₂) (h.up (u:=0) (v:=r) (by omega) (by omega))
    (h.nn _) (mul_nonneg (Nat.cast_nonneg _) (fall_nn _ _)))
    (mul_le_mul h₂ (h.up (u:=1) (v:=r) (by omega) (by omega))
    (h.nn _) (mul_nonneg (Nat.cast_nonneg _) (fall_nn _ _))) hs
  simp only [tab,flat_next,lag_next,flat_zero,Nat.zero_add,fall_one,
    show flat k t r = fall k r from if_neg (by omega),
    show flat l s r = fall l r from if_neg (by omega),Nat.cast_add,Nat.cast_one,
    add_sub_cancel_right,sub_self,show (1:ℤ)+1 = 2 by omega]
  linarith only [mul_le_mul_of_nonneg_right p₀ (mul_nonneg hs.1 ht.1),
    mul_le_mul_of_nonneg_right p₁ (mul_nonneg (Nat.cast_nonneg (α:=ℝ) l)
      (mul_nonneg (sub_nonneg.mpr hs.2) ht.1)),
    mul_le_mul_of_nonneg_right p₂ (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k)
      (mul_nonneg hs.1 (sub_nonneg.mpr ht.2)))]

end Votes.Caps
#print axioms Votes.Caps.tab_one

