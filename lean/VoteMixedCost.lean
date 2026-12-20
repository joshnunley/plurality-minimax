import VoteMinor

open Finset Function
noncomputable section
namespace Votes.Caps

/-- Four products of outside coefficients in the two mixed cases. -/
def cost (a c s t x u : ℝ) := a*s^2*(1-t)*x+c*s*(1-s)*t*u
def pay (a c s t v w : ℝ) := a*s*t*(1-t)*v+c*(1-s)*t^2*w
def gap (a c s t : ℝ) := (t-s)*(a*s*(1-t)+c*t*(1-s))

variable {a c d s t x u v w x' u' v' w' z : ℝ}

theorem one_side (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (huv : u ≤ v) (huw : u ≤ w) :
    gap a c s t * u + a*s^2*(1-t)*(u-x) ≤ pay a c s t v w - cost a c s t x u := by
  have h₁ := mul_nonneg (mul_nonneg (mul_nonneg ha hs.1) ht.1) (sub_nonneg.mpr ht.2)
  have h₂ := mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hs.2)) (sq_nonneg t)
  unfold gap pay cost
  linarith only [mul_le_mul_of_nonneg_left huv h₁,mul_le_mul_of_nonneg_left huw h₂]

theorem penalty (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hts : t ≤ s) :
    (a-c)*(s-t)^2 ≤ a*s^2*(1-t) := by
  have h : 0 ≤ 2*s-s^2-t := by
    linarith only [hts,mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  linarith only [mul_nonneg ha (mul_nonneg ht.1 h),mul_nonneg hc (sq_nonneg (s-t))]

theorem two_sides (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hd' : a-c ≤ d)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hts : t ≤ s)
    (hx : 0 ≤ x) (hxu : x ≤ u) (huv : u ≤ v) (huw : u ≤ w)
    (hxu' : x' ≤ u') (huv' : u' ≤ v') (huw' : u' ≤ w') (hu : u ≤ u') (hz : x ≤ z) :
    cost a c s t x u + cost a c t s x' u' ≤
    pay a c s t v w + pay a c t s v' w' + d*((s-t)^2*z) := by
  have hg : 0 ≤ gap a c t s := mul_nonneg (sub_nonneg.mpr hts)
    (add_nonneg (mul_nonneg (mul_nonneg ha ht.1) (sub_nonneg.mpr hs.2))
      (mul_nonneg (mul_nonneg hc hs.1) (sub_nonneg.mpr ht.2)))
  have hp := mul_nonneg (mul_nonneg (mul_nonneg ha (sq_nonneg t)) (sub_nonneg.mpr hs.2))
    (sub_nonneg.mpr hxu')
  have h₁ := one_side (x:=x) ha hc hs ht huv huw
  have h₂ := one_side (x:=x') ha hc ht hs huv' huw'
  have h₃ := mul_le_mul_of_nonneg_left hu hg
  unfold gap at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,hp,mul_le_mul_of_nonneg_right (penalty ha hc hs ht hts)
    (sub_nonneg.mpr hxu),mul_le_mul_of_nonneg_right hd' (mul_nonneg (sq_nonneg (s-t)) hx),
    mul_le_mul_of_nonneg_left hz (mul_nonneg hd (sq_nonneg (s-t)))]

end Votes.Caps
#print axioms Votes.Caps.two_sides

