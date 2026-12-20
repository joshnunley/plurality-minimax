import VoteOne

open Finset Function
noncomputable section
namespace Votes.Caps

variable {k l r a b : ℕ} {s t : ℝ} {R : Row}

theorem tab_zero (hkl : k < l) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (h : Packed R (0+(r+1))) :
    tab k l s t R (r+1) 0 ≤ tab k l s t R 0 (r+1) := by
  rcases Nat.eq_zero_or_pos r with rfl|hr
  · have hp := mul_le_mul (Nat.cast_le.mpr hkl.le : (k:ℝ) ≤ l)
      (h.up (u:=0) (v:=1) (by omega) (by omega)) (h.nn _) (Nat.cast_nonneg _)
    simp only [tab,flat_next,lag_next,flat_zero,lag_zero,fall_one,
      Nat.cast_one,Nat.cast_zero,sub_self,zero_add]
    linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg (s*t))]
  have h₁ := fall_dominant hkl r
  have h₂ := fall_large hkl.le hr
  have h₃ := fall_small hkl.le r
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) (fall_nn k r)
  have p₀ := mix_high (mul_le_mul h₃ (h.up (u:=0) (v:=1) (by omega) (by omega))
    (h.nn _) hn) (le_refl _) hs
  have p₁ := mix_low (mul_le_mul h₁ (h.up (u:=1) (v:=(r:ℤ)+1) (by omega) (by omega))
    (h.nn _) (fall_nn _ _)) (mul_le_mul h₂ (h.up (u:=1) (v:=r) (by omega) (by omega))
    (h.nn _) (mul_nonneg (Nat.cast_nonneg _) (fall_nn _ _))) ht
  simp only [tab,flat_next,lag_next,flat_zero,lag_zero,
    show flat k t r = fall k r from if_neg (by omega),
    show flat l s r = fall l r from if_neg (by omega),Nat.cast_add,Nat.cast_one,
    Nat.cast_zero,add_sub_cancel_right,zero_add]
  linarith only [mul_le_mul_of_nonneg_left (p₀.trans p₁) (mul_nonneg hs.1 ht.1)]

/-- Compare the two orders at every fixed pair of combined deficits,
without assuming consecutive incumbent counts. -/
theorem table_order (hkl : k < l) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hab : a < b) (h : Packed R (a+b)) :
    tab k l s t R b a ≤ tab k l s t R a b := by
  cases b with
  | zero => omega
  | succ r =>
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · exact tab_zero hkl hs ht h
    by_cases he : a = 1
    · subst a
      exact tab_one hkl hs ht (by omega) h
    exact tab_far hkl hs ht (by omega) hab h

end Votes.Caps
#print axioms Votes.Caps.table_order

