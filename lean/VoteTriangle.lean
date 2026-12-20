import VoteSquare
import VoteMomentsNN

open Finset Function
noncomputable section
namespace Votes.Caps

open intervalIntegral

def triangle (f : ℝ → ℝ) : Plane := fun s t => (max (s-t) 0)^2 * f t

theorem triangle_cont {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (uncurry (triangle f)) :=
  (((continuous_fst.sub continuous_snd).max continuous_const).pow 2).mul (hf.comp continuous_snd)

theorem onecut {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    avg (fun s => (max (s-t) 0)^2) = (1-t)^3/3 := by
  have h : Continuous (fun s : ℝ => (max (s-t) 0)^2) :=
    ((continuous_id.sub continuous_const).max continuous_const).pow 2
  have ha : (∫ s in (0:ℝ)..t, (max (s-t) 0)^2) = ∫ _ in (0:ℝ)..t, (0:ℝ) := by
    apply integral_congr
    rw [Set.uIcc_of_le ht.1]
    intro s hs
    simp [max_eq_right (sub_nonpos.mpr hs.2)]
  have hb : (∫ s in t..(1:ℝ), (max (s-t) 0)^2) = ∫ s in t..(1:ℝ), (s-t)^2 := by
    apply integral_congr
    rw [Set.uIcc_of_le ht.2]
    intro s hs
    simp only [max_eq_left (sub_nonneg.mpr hs.1)]
  rw [avg,←integral_add_adjacent_intervals (h.intervalIntegrable 0 t) (h.intervalIntegrable t 1),
    ha,hb,integral_comp_sub_right (fun s : ℝ => s^2) t,integral_pow]
  norm_num

theorem triangle_bound {f : ℝ → ℝ} (hf : PolyNN f) : square (triangle f) ≤ B f / 6 := by
  have he : square (fun s t => triangle f t s) = (1/3)*cubeB f := by
    unfold square cubeB
    rw [←avg_left]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro s hs
    change avg (fun t => (max (t-s) 0)^2 * f s) = _
    rw [avg_right,onecut hs];ring
  rw [square_flip (triangle_cont hf.cont),he]
  linarith only [(estimates hf).2.2.2]

variable {f : ℝ → ℝ}

theorem T_nonneg (hf : PolyNN f) : 0 ≤ T f :=
  avg_nn fun _ ht => mul_nonneg ht.1 (hf.nn ht.1)

theorem B_nonneg (hf : PolyNN f) : 0 ≤ B f :=
  avg_nn fun _ ht => mul_nonneg (sub_nonneg.mpr ht.2) (hf.nn ht.1)

theorem TT_nonneg (hf : PolyNN f) : 0 ≤ TT f :=
  avg_nn fun t ht => mul_nonneg (sq_nonneg t) (hf.nn ht.1)

theorem TB_nonneg (hf : PolyNN f) : 0 ≤ TB f :=
  avg_nn fun _ ht => mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (hf.nn ht.1)

theorem B_scale (a : ℝ) (f : ℝ → ℝ) : B (fun t => a*f t) = a*B f := by
  unfold B
  rw [←avg_left]
  apply congrArg avg
  funext t
  ring

end Votes.Caps
#print axioms Votes.Caps.triangle_bound

