import VoteFall

open Finset Function
noncomputable section
namespace Votes.Caps

/-- Weights at a given deficit in the unmarked member of a pair. -/
def flat (k : ℕ) (t : ℝ) (a : ℕ) : ℝ :=
  if a = 0 then t else fall k a

def lag (k : ℕ) (t : ℝ) (a : ℕ) : ℝ :=
  if a = 0 then 0 else flat k t (a-1)

@[simp] theorem flat_zero (k : ℕ) (t : ℝ) : flat k t 0 = t := if_pos rfl
@[simp] theorem flat_next (k : ℕ) (t : ℝ) (a : ℕ) : flat k t (a+1) = fall k (a+1) :=
  if_neg (by omega)
@[simp] theorem lag_zero (k : ℕ) (t : ℝ) : lag k t 0 = 0 := if_pos rfl
@[simp] theorem lag_next (k : ℕ) (t : ℝ) (a : ℕ) : lag k t (a+1) = flat k t a := by
  simp [lag]

/-- R is the product of the two outside coefficients at complementary
residual counts. Its argument changes with the split of deficits. -/
structure Packed (R : Row) (m : ℕ) : Prop where
  nn : Nonneg R
  up : ∀ {u v : ℤ}, u ≤ v → u+v ≤ (m:ℤ)+3 → R u ≤ R v

def tab (k l : ℕ) (s t : ℝ) (R : Row) (a b : ℕ) : ℝ :=
  flat k t a * flat l s b * (s*t) * R b +
  lag k t a * flat l s b * ((l:ℝ)*(1-s)*t) * R (b+1) +
  flat k t a * lag l s b * ((k:ℝ)*s*(1-t)) * R ((b:ℤ)-1) +
  lag k t a * lag l s b * ((l:ℝ)*k*(1-s)*(1-t)) * R b

variable {k l a b : ℕ} {s t : ℝ} {R : Row}

theorem tab_far (hkl : k < l) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : 2 ≤ a) (hab : a < b) (hr : Packed R (a+b)) :
    tab k l s t R b a ≤ tab k l s t R a b := by
  have h₁ : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  have h₂ : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h₃ := hs.1
  have h₄ := ht.1
  have hc {i j u v : ℕ} {x y : ℤ} {z : ℝ}
      (hi : i ≤ j) (hu : u ≤ v) (hd : j-i = v-u) (he : k-i ≤ l-u)
      (hxy : x ≤ y) (hB : x+y ≤ ((a+b:ℕ):ℤ)+3) (hz : 0 ≤ z) :
      fall k j * fall l u * z * R x ≤ fall k i * fall l v * z * R y :=
    mul_le_mul (mul_le_mul_of_nonneg_right (fall_slide hi hu hd he) hz)
      (hr.up hxy hB) (hr.nn _) (mul_nonneg (mul_nonneg (fall_nn _ _) (fall_nn _ _)) hz)
  simp only [tab,lag,flat,if_neg (show b ≠ 0 by omega),if_neg (show a ≠ 0 by omega),
    if_neg (show b-1 ≠ 0 by omega),if_neg (show a-1 ≠ 0 by omega)]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  all_goals apply hc <;> first | omega | positivity

end Votes.Caps
#print axioms Votes.Caps.tab_far

