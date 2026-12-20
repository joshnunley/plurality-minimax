import VoteCaps
import Mathlib.Data.Nat.Factorial.Basic

open Finset Function
noncomputable section
namespace Votes.Caps

def fall (k r : ℕ) : ℝ := k.descFactorial r

variable {k l a b c d : ℕ}

theorem fall_nn (k r : ℕ) : 0 ≤ fall k r := Nat.cast_nonneg _

@[simp] theorem fall_zero (k : ℕ) : fall k 0 = 1 := by simp [fall]

@[simp] theorem fall_one (k : ℕ) : fall k 1 = k := by simp [fall]

theorem fall_succ (k r : ℕ) : fall k (r+1) = ((k-r:ℕ):ℝ) * fall k r := by
  simp [fall]

theorem fall_top (k r : ℕ) : fall (k+1) (r+1) = ((k:ℝ)+1) * fall k r := by
  unfold fall
  rw [Nat.succ_descFactorial_succ,Nat.cast_mul,Nat.cast_succ]

theorem fall_le (hkl : k ≤ l) (r : ℕ) : fall k r ≤ fall l r :=
  Nat.cast_le.mpr (Nat.descFactorial_le r hkl)

theorem fall_factor (hab : a ≤ b) (k : ℕ) :
    fall (k-a) (b-a) * fall k a = fall k b := by
  unfold fall
  rw [←Nat.cast_mul,Nat.descFactorial_mul_descFactorial hab]

theorem fall_slide (hab : a ≤ b) (hcd : c ≤ d) (hd : b-a = d-c) (hle : k-a ≤ l-c) :
    fall k b * fall l c ≤ fall k a * fall l d := by
  rw [←fall_factor hab k,←fall_factor hcd l,hd]
  linarith only [mul_le_mul_of_nonneg_right (fall_le hle (d-c))
    (mul_nonneg (fall_nn k a) (fall_nn l c))]

theorem fall_ratio (hkl : k ≤ l) (hab : a ≤ b) :
    fall k b * fall l a ≤ fall k a * fall l b :=
  fall_slide hab hab rfl (by omega)

theorem fall_dominant (hkl : k < l) (r : ℕ) :
    (l:ℝ)*fall k r ≤ fall l (r+1) := by
  cases l with
  | zero => omega
  | succ m =>
    rw [fall_top,Nat.cast_succ]
    exact mul_le_mul_of_nonneg_left (fall_le (show k ≤ m by omega) _) (by positivity)

theorem fall_small (hkl : k ≤ l) (r : ℕ) :
    fall k (r+1) ≤ (l:ℝ)*fall k r := by
  rw [fall_succ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (fall_nn _ _)

theorem fall_large (hkl : k ≤ l) (ha : 1 ≤ a) :
    (l:ℝ)*fall k a ≤ (k:ℝ)*fall l a := by
  have h := fall_ratio hkl ha
  rw [fall_one,fall_one,mul_comm (fall k a)] at h
  exact h

end Votes.Caps
#print axioms Votes.Caps.fall_slide
#print axioms Votes.Caps.fall_dominant

