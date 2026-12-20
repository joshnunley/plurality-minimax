import VoteFall

open Finset Function
noncomputable section
namespace Votes.Caps

variable {k l g : ℕ}

theorem fall_diff (k g : ℕ) :
    fall (k+1) (g+1) - fall k (g+1) = ((g:ℝ)+1) * fall k g := by
  by_cases hk : g ≤ k
  · rw [fall_top,fall_succ,Nat.cast_sub hk]
    ring
  have hz : fall k g = 0 := by
    rw [fall,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k < g),Nat.cast_zero]
  rw [fall_top,fall_succ,hz];ring

theorem fall_real (k g : ℕ) :
    fall k (g+1) = ((k:ℝ)-g)*fall k g := by
  by_cases h : g ≤ k
  · rw [fall_succ,Nat.cast_sub h]
  have hz : fall k g = 0 := by
    rw [fall,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k < g),Nat.cast_zero]
  rw [fall_succ,hz];ring

theorem fall_prev (hk : 1 ≤ k) (g : ℕ) :
    (k:ℝ) * fall (k-1) g = ((k:ℝ)-g)*fall k g := by
  cases k with
  | zero => omega
  | succ k => rw [←fall_real,fall_top,Nat.cast_succ,Nat.add_sub_cancel]

theorem fall_one_less (hkl : l < k) (g : ℕ) :
    (k:ℝ) * fall l g ≤ ((k:ℝ)-g)*fall k g := by
  rw [← fall_prev (by omega)]
  exact mul_le_mul_of_nonneg_left (fall_le (by omega) _) (Nat.cast_nonneg _)

theorem fall_two_less (hkl : l+2 ≤ k) (hg : g ≤ k) :
    (k:ℝ)^2 * fall l g ≤ ((k:ℝ)-g)^2 * fall k g := by
  have h : 0 ≤ (k:ℝ)-g := sub_nonneg.mpr (Nat.cast_le.mpr hg)
  have ha := fall_one_less (by omega : l < k-1) g
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at ha
  have hb : (k:ℝ) * fall l g ≤ ((k:ℝ)-g)*fall (k-1) g := by
    linarith only [ha,fall_le (by omega : l ≤ k-1) g]
  have hc := fall_prev (by omega : 1 ≤ k) g
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) k),
    congrArg (fun t => ((k:ℝ)-g)*t) hc]

theorem fall_next (k g : ℕ) :
    fall (k+1) (g+3) = ((k:ℝ)+1) * (((k:ℝ)-g)*((k:ℝ)-g-1)) * fall k g := by
  rw [fall_top k (g+2),fall_real k (g+1),fall_real k g,Nat.cast_add,Nat.cast_one]
  ring

theorem fall_gain (hkl : l ≤ k) (g : ℕ) :
    ((g:ℝ)+3) * (((k:ℝ)-g)*((k:ℝ)-g-1)) * fall k g ≤
    fall (k+1) (g+3) - fall l (g+3) := by
  have h := fall_diff k (g+2)
  rw [fall_real k (g+1),fall_real k g] at h
  push_cast at h
  linarith only [h,fall_le hkl (g+3)]

end Votes.Caps
#print axioms Votes.Caps.fall_two_less
#print axioms Votes.Caps.fall_gain

