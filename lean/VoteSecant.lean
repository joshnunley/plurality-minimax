import VoteCompression
open Finset Function
noncomputable section
namespace Votes
namespace Rival
variable {A : Type} [Fintype A] {n : ℕ}

theorem win3_mono {x y h : ℝ} (hl : 0 ≤ h) (hu : h < 1) (hx : x < y) (hy : y ≤ 1) :
    win3 x h < win3 y h := by
  have hq : 0 < 1+h*(1-y-x) := by
    linarith only [hu,mul_nonneg hl (by linarith : 0 ≤ 2-y-x)]
  unfold win3
  linarith only [mul_pos hq (sub_pos.mpr hx)]

theorem win4_mono {x y h : ℝ} (hl : 0 ≤ h) (hu : h ≤ 2/3) (hx : x < y) :
    win4 x h < win4 y h := by
  have he : 0 < 12 - h*(13+4*h+4*h^2) := by
    have h2 := mul_self_le_mul_self hl hu
    have hp : 13+4*h+4*h^2 ≤ 157/9 := by linarith only [hu,h2]
    linarith only [mul_le_mul_of_nonneg_left hp hl,hu]
  have hp : 0 < 12-h*(13+4*h+4*h^2) + h*((6*(x+y)-7-2*h)^2+12*(y-x)^2) :=
    add_pos_of_pos_of_nonneg he (by positivity)
  unfold win4
  linarith only [mul_pos (sub_pos.mpr hx) hp]

theorem upper_segment {x h : ℝ} (hh : 2/3 ≤ h) (hl : h ≤ x) (hu : x ≤ (1+h)/2) :
    1-win4 x h ≤ (1-x)*(1-h)*(1+h/2) := by
  have hx : x ≤ 1 := by linarith
  have hm : (1+h)/2 ≤ x*(3+2*h-4*x) := by
    linarith only [mul_nonneg (by linarith : 0 ≤ 1+h-2*x) (by linarith : 0 ≤ 2*x-1/2)]
  unfold win4
  linarith only [mul_le_mul_of_nonneg_left hm
    (mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ h))]

theorem upper_trial {x h d u : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (hu' : u < 1)
    (hh : 2/3 ≤ h) (hh' : h < 1) (hx : front u h ≤ x) (hx' : x ≤ (1+h)/2) :
    (d+h)*(1-win4 x h) < (d+1/2)*(1-win4 (front u (1/2)) (1/2)) := by
  have h0 : 0 ≤ h := by linarith
  have hp : x ≥ h := by
    unfold front at hx
    linarith only [hx,mul_nonneg hu (sub_nonneg.mpr hh'.le)]
  have he := upper_segment hh hp hx'
  have hr : 1-x ≤ (1-u)*(1-h) := by unfold front at hx; linarith only [hx]
  have ht : (d+h)*(1-h) ≤ (d+2/3)*(1/3) := by
    linarith only [mul_nonneg (show 0 ≤ h-2/3 by linarith)
      (show 0 ≤ d+h-1/3 by linarith)]
  have hw : (1-h)*(1+h/2) ≤ 4/9 := by nlinarith only [hh,sq_nonneg (h-2/3)]
  have hv : (d+h)*(1-h)*((1-h)*(1+h/2)) < (d+1/2)/4 := by
    have hz := mul_le_mul ht hw
      (mul_nonneg (sub_nonneg.mpr hh'.le) (by positivity)) (by positivity)
    linarith only [hz,hd]
  have h₁ : (d+h)*(1-win4 x h) ≤ (1-u)*((d+h)*(1-h)*((1-h)*(1+h/2))) := by
    apply (mul_le_mul_of_nonneg_left he (add_nonneg hd h0)).trans
    linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ (d+h)*(1-h)*(1+h/2) from
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hh'.le)) (by positivity))]
  apply (h₁.trans_lt (mul_lt_mul_of_pos_left hv (sub_pos.mpr hu'))).trans_le
  unfold win4 front
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hu'.le)
    (show 0 ≤ d+1/2 by positivity)) (sq_nonneg u)]

end Rival
end Votes
#print axioms Votes.Rival.upper_trial
