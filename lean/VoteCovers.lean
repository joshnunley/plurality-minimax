import VoteGroup

open Finset Function
noncomputable section
namespace Votes.Caps

namespace Group
variable {l h g : ℕ}

def covers (l h g : ℕ) : Prop :=
  0 ≤ (U l h g - D l h g * ((l:ℝ)+h+1) - J l h g) *
    ((l:ℝ)+h+1)^2 * ((l:ℝ)+h+2) +
    (J l (h+1) (g+3) + ((l:ℝ)+h+2) * C l (h+1) (g+3))

theorem clears {x y : ℝ} (hl : 1 ≤ l)
    (hb : 0 ≤ allowance ((l:ℝ)+h) h g l x y)
    (hu : (l:ℝ)*fall (l+h) g * x ≤ ((l:ℝ)+h)^2 * U l h g)
    (hd : ((l:ℝ)+h)^2 * D l h g ≤ (l:ℝ)*fall (l+h) g * y) :
    covers l h g := by
  have ht : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hn : 0 < ((l:ℝ)+h)^2 := by positivity
  have hm : 0 ≤ ((l:ℝ)+h+1)^2 * ((l:ℝ)+h+2) := by positivity
  have hs := mul_nonneg (mul_nonneg ht.le (fall_nn (l+h) g)) hb
  have he := mul_le_mul_of_nonneg_right hu hm
  have he' := mul_le_mul_of_nonneg_right hd
    (mul_nonneg (show (0:ℝ) ≤ l+h+1 by positivity) hm)
  have hc := mul_le_mul_of_nonneg_left (nextC l h g)
    (mul_nonneg hn.le (show (0:ℝ) ≤ l+h+2 by positivity))
  unfold covers
  apply nonneg_of_mul_nonneg_left _ hn
  rw [nextJ,J]
  unfold allowance at hs
  linarith only [hs,he,he',hc]

theorem covers_flat (hg : 1 ≤ g) (hgl : g ≤ l) : covers l 0 g := by
  have h := flat_cases hg hgl
  unfold flatBudget at h
  have hl : 1 ≤ l := by omega
  refine clears (x:=3*(l:ℝ)*l*g) (y:=(l:ℝ)^2) hl (by simpa using h) ?_ ?_
  · simp only [U,Nat.cast_zero,add_zero]
    linarith only [congrArg (fun z => (l:ℝ)^3*z) (fall_prev hl g)]
  · simp only [D,loss,a,c,Nat.zero_sub,Nat.cast_zero,zero_add,one_mul,zero_mul,sub_zero,
      max_eq_right (Nat.cast_nonneg (α:=ℝ) l),add_zero]
    exact le_of_eq (by ring)

theorem covers_step (hh : 1 ≤ h) (hg : 1 ≤ g) (hgl : g ≤ l)
    (hex : ¬(h = 1 ∧ g = 1 ∧ l = 1)) : covers l h g := by
  have h₀ := step_cases hh hg hgl hex
  unfold stepBudget at h₀
  apply clears (by omega) h₀
  · have he := fall_two_less (by omega : l-1+2 ≤ l+h) (by omega : g ≤ l+h)
    rw [Nat.cast_add] at he
    unfold U
    linarith only [mul_le_mul_of_nonneg_left he
      (show (0:ℝ) ≤ 3*(h+1)*l^2 by positivity)]
  · have he := fall_one_less (by omega : l < l+h) g
    rw [Nat.cast_add] at he
    unfold D
    have hx := mul_le_mul_of_nonneg_left (loss_le l h)
      (mul_nonneg (sq_nonneg ((l:ℝ)+h)) (fall_nn l g))
    linarith only [hx,mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2*(l+h)*l by positivity)]

theorem covers_all (hl : 1 ≤ l) (h : ℕ) (hg : 1 ≤ g) : covers l h g := by
  by_cases he : l < g
  · have hz : fall l g = 0 := by simp [fall,Nat.descFactorial_eq_zero_iff_lt.mpr he]
    have hz' : fall (l-1) g = 0 := by
      rw [fall,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : l-1 < g),Nat.cast_zero]
    have ht : 0 ≤ U l h g - D l h g * ((l:ℝ)+h+1) - J l h g := by
      rw [U,D,J,hz,hz']
      linarith only [mul_nonneg (show (0:ℝ) ≤ (h+3)*l^2 by positivity) (fall_nn (l+h) g)]
    unfold covers
    exact add_nonneg (mul_nonneg (mul_nonneg ht (sq_nonneg _)) (by positivity))
      (add_nonneg (Jnn _ _ _) (mul_nonneg (by positivity) (Cnn _ _ _)))
  by_cases h' : h = 0
  · subst h;exact covers_flat hg (by omega)
  by_cases hx : h = 1 ∧ g = 1 ∧ l = 1
  · obtain ⟨rfl,rfl,rfl⟩ := hx
    norm_num [covers,U,D,J,C,loss,a,c,fall,Nat.descFactorial]
  exact covers_step (by omega) hg (by omega) hx
end Group

end Votes.Caps
#print axioms Votes.Caps.Group.covers_all

