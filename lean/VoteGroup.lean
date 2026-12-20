import VoteFactorSteps
import VoteBudgetCases

open Finset Function
noncomputable section
namespace Votes.Caps

/-! Arithmetic of the paired deficits with the falling factorial
kept inside each term. The parameters are (low count, difference, gap). -/
namespace Group

def a (l h : ℕ) := ((h:ℝ)+1)*l
def c (l h : ℕ) := ((h-1:ℕ):ℝ)*((l:ℝ)+h)
def loss (l h : ℕ) := max 0 (a l h - c l h)
def C (l h g : ℕ) := (fall (l+h) g - fall l g)*(a l h+2*c l h)
def D (l h g : ℕ) := fall l g * loss l h

/-- These last two numerators have the common denominator l+h+1. -/
def U (l h g : ℕ) := 3*((h:ℝ)+1)*l^2*(fall (l+h) g - fall (l-1) g)
def J (l h g : ℕ) := 2*(h:ℝ)*l^2 * fall (l+h) g

theorem ann (l h : ℕ) : 0 ≤ a l h := by unfold a;positivity
theorem cnn (l h : ℕ) : 0 ≤ c l h := by unfold c;positivity
theorem lnn (l h : ℕ) : 0 ≤ loss l h := le_max_left _ _
theorem Cnn (l h g : ℕ) : 0 ≤ C l h g := mul_nonneg
  (sub_nonneg.mpr (fall_le (by omega : l ≤ l+h) _))
  (add_nonneg (ann l h) (mul_nonneg (by norm_num) (cnn l h)))
theorem Dnn (l h g : ℕ) : 0 ≤ D l h g := mul_nonneg (fall_nn _ _) (lnn _ _)
theorem Unn (l h g : ℕ) : 0 ≤ U l h g :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (fall_le (by omega : l-1 ≤ l+h) _))
theorem Jnn (l h g : ℕ) : 0 ≤ J l h g := mul_nonneg (by positivity) (fall_nn _ _)

theorem loss_le (l h : ℕ) : loss l h ≤ 2*(l:ℝ) := by
  rw [loss,max_le_iff]
  refine ⟨by positivity,?_⟩
  unfold a c
  by_cases he : h = 0
  · subst h;simp;linarith
  have hu : (1:ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  rw [Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one]
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (Nat.cast_nonneg (α:=ℝ) h)]

theorem nextC (l h g : ℕ) :
    ((g:ℝ)+3) * (((l:ℝ)+h-g)*((l:ℝ)+h-g-1)) * fall (l+h) g * ((3*(h:ℝ)+2)*l) ≤
      C l (h+1) (g+3) := by
  have he := fall_gain (by omega : l ≤ l+h) g
  rw [Nat.cast_add] at he
  have h₁ : (3*(h:ℝ)+2)*l ≤ a l (h+1)+2*c l (h+1) := by
    rw [a,c,Nat.add_sub_cancel,Nat.cast_succ]
    linarith only [sq_nonneg (h:ℝ),Nat.cast_nonneg (α:=ℝ) h]
  rw [C,←Nat.add_assoc]
  exact mul_le_mul he h₁ (by positivity)
    (sub_nonneg.mpr (fall_le (by omega : l ≤ l+h+1) _))

theorem nextJ (l h g : ℕ) :
    J l (h+1) (g+3) = 2*((h:ℝ)+1)*l^2 * (((l:ℝ)+h+1) *
      (((l:ℝ)+h-g)*((l:ℝ)+h-g-1)) * fall (l+h) g) := by
  rw [J,← Nat.add_assoc,fall_next]
  push_cast
  rfl
end Group

end Votes.Caps
#print axioms Votes.Caps.Group.nextC
#print axioms Votes.Caps.Group.nextJ

