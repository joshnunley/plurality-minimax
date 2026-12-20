import VoteAtomFactor

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

def weightK (v t : ℝ) := 1 + v*(1-cos t)
def offsetK (h t : ℝ) := h+1-(h-1)*cos t
def primK (h t : ℝ) := t + 2*arctan (((h-1)*sin t)/offsetK h t)

theorem weightK_pos {v : ℝ} (hv : 0 ≤ v) (t : ℝ) : 0 < weightK v t :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hv (sub_nonneg.mpr (cos_le_one _)))

theorem offsetK_pos {h : ℝ} (hh : 1 ≤ h) (t : ℝ) : 0 < offsetK h t := by
  unfold offsetK
  linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (cos_le_one t))]

theorem kernel_eq {h v : ℝ} (he : h^2 = 1+2*v) (t : ℝ) :
    (offsetK h t)^2 + ((h-1)*sin t)^2 = 4*weightK v t := by
  unfold offsetK weightK
  linarith only [congrArg (fun y : ℝ => (h-1)^2*y) (sin_sq_add_cos_sq t),
    congrArg (fun y : ℝ => (2-2*cos t)*y) he]

theorem kernel_derive {h v : ℝ} (hv : 0 ≤ v) (hh : 1 ≤ h) (he : h^2 = 1+2*v) (t : ℝ) :
    HasDerivAt (primK h) (h/weightK v t) t := by
  have hd : HasDerivAt (offsetK h) ((h-1)*sin t) t := by
    convert! (((hasDerivAt_cos t).const_mul (h-1)).const_sub (h+1)) using 1
    ring
  have hp := offsetK_pos hh t
  have hk := weightK_pos hv t
  have ha := (hasDerivAt_id' t).add ((((hasDerivAt_sin t).const_mul (h-1)).div
    hd hp.ne').arctan.const_mul 2)
  have ha' : 1+(((h-1)*sin t) / offsetK h t)^2 =
      4*weightK v t / (offsetK h t)^2 := by
    rw [←kernel_eq he]
    field_simp
  convert! ha using 1
  simp only [Pi.div_apply]
  rw [ha']
  field_simp
  have hb := kernel_eq he t
  unfold offsetK at *
  linarith only [hb,congrArg (fun z : ℝ => z*(h-1)^2) (sin_sq_add_cos_sq t)]

theorem kernel_integral {h v : ℝ} (hv : 0 ≤ v) (hh : 1 ≤ h) (he : h^2 = 1+2*v) :
    (∫ t in (0:ℝ)..2*π, h/weightK v t) = 2*π := by
  have hc : Continuous (fun t => h/weightK v t) :=
    continuous_const.div (continuous_const.add (continuous_const.mul
      (continuous_const.sub continuous_cos))) (fun t => (weightK_pos hv t).ne')
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => kernel_derive hv hh he t)
    (hc.intervalIntegrable _ _)]
  simp [primK]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.kernel_integral

