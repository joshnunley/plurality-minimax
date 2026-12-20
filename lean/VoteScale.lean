import VoteCovers

open Finset Function
noncomputable section
namespace Votes.Caps

def row (x r : ℝ) (k : ℕ) := (x/r)^k / (k.factorial:ℝ)^3
def scale (x r : ℝ) (l h g : ℕ) := row x r (l+h) * row x r l * (r^g-1) / x

variable {x r : ℝ} {l h g : ℕ}

theorem row_nonneg (hx : 1 ≤ x) (hr : 1 ≤ r) (k : ℕ) : 0 ≤ row x r k :=
  div_nonneg (pow_nonneg (div_nonneg (zero_le_one.trans hx) (zero_le_one.trans hr)) _)
    (by positivity)

theorem scale_nn (hx : 1 ≤ x) (hr : 1 ≤ r) (l h g : ℕ) : 0 ≤ scale x r l h g :=
  div_nonneg (mul_nonneg (mul_nonneg (row_nonneg hx hr _) (row_nonneg hx hr _))
    (sub_nonneg.mpr (one_le_pow₀ hr))) (zero_le_one.trans hx)

theorem row_step (hr : 1 ≤ r) (k : ℕ) (x : ℝ) :
    row x r (k+1) * r * ((k:ℝ)+1)^3 = row x r k * x := by
  have hr' := zero_lt_one.trans_le hr
  have hk : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [row,row,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

theorem scale_step (hx : 1 ≤ x) (hr : 1 ≤ r) (l h g : ℕ) :
    scale x r l h g ≤ scale x r l (h+1) (g+3) * ((l:ℝ)+h+1)^3 := by
  have hm : r*(r^g-1) ≤ r^(g+3)-1 := by
    have he := pow_le_pow_right₀ hr (by omega : g+1 ≤ g+3)
    rw [pow_succ] at he
    linarith only [hr,he]
  have hh := row_step hr (l+h) x
  rw [Nat.cast_add] at hh
  have hc : row x r (l+h) ≤ row x r (l+h+1) * r * ((l:ℝ)+h+1)^3 := by
    rw [hh]
    exact le_mul_of_one_le_right (row_nonneg hx hr _) hx
  rw [scale,scale,←Nat.add_assoc,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans hx)
  have h₁ := mul_le_mul_of_nonneg_right hc (mul_nonneg (row_nonneg hx hr l)
    (sub_nonneg.mpr (one_le_pow₀ hr (n:=g))))
  have h₂ := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (mul_nonneg (row_nonneg hx hr (l+h+1)) (row_nonneg hx hr l))
      (show 0 ≤ ((l:ℝ)+h+1)^3 by positivity))
  linarith only [h₁,h₂]

namespace Group

def carry (l h g : ℕ) := J l h g / ((l:ℝ)+h+1) + C l h g

theorem carry_nn (l h g : ℕ) : 0 ≤ carry l h g :=
  add_nonneg (div_nonneg (Jnn _ _ _) (by positivity)) (Cnn _ _ _)

theorem step (hl : 1 ≤ l) (h : ℕ) (hg : 1 ≤ g) :
    J l h g / ((l:ℝ)+h+1) ≤
    U l h g / ((l:ℝ)+h+1) - D l h g + carry l (h+1) (g+3) / ((l:ℝ)+h+1)^3 := by
  have he := covers_all hl h hg
  unfold covers at he
  rw [carry,Nat.cast_succ,show (l:ℝ)+(h+1)+1=l+h+2 by ring]
  have h₁ : 0 < (l:ℝ)+h+1 := by positivity
  have h₂ : 0 < (l:ℝ)+h+2 := by positivity
  field_simp
  linarith only [he]

end Group

end Votes.Caps
#print axioms Votes.Caps.scale_step
#print axioms Votes.Caps.Group.step

