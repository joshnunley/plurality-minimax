import VotePositive

open Finset Function
noncomputable section
namespace Votes.Caps

def moment (f : ℝ → ℝ) (n : ℕ) := avg (fun t => t^n * f t)

def T (f : ℝ → ℝ) := avg (fun t => t * f t)
def B (f : ℝ → ℝ) := avg (fun t => (1-t) * f t)
def TT (f : ℝ → ℝ) := avg (fun t => t^2 * f t)
def TB (f : ℝ → ℝ) := avg (fun t => t*(1-t) * f t)
def cubeB (f : ℝ → ℝ) := avg (fun t => (1-t)^3 * f t)

theorem moment_mono (a : ℝ) (m n : ℕ) :
    moment (fun t => a*t^m) n = a * (((m:ℝ)+n)+1)⁻¹ := by
  have h : (fun t : ℝ => t^n * (a*t^m)) = fun t => a*t^(m+n) := by
    funext t;rw [pow_add];ring
  rw [moment,h,avg_left,avg_power,Nat.cast_add]

theorem moment_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (n : ℕ) :
    moment (fun t => f t+g t) n = moment f n + moment g n := by
  simp only [moment,mul_add]
  exact avg_add ((continuous_id.pow _).mul hf) ((continuous_id.pow _).mul hg)

variable {f : ℝ → ℝ}

theorem T_eq (f : ℝ → ℝ) : T f = moment f 1 := by simp [moment,T]
theorem B_eq (hf : Continuous f) : B f = moment f 0 - moment f 1 := by
  simp only [moment,pow_zero,pow_one,one_mul,B,sub_mul]
  exact avg_sub hf (continuous_id.mul hf)

theorem TB_eq (hf : Continuous f) : TB f = moment f 1 - moment f 2 := by
  have he : (fun t : ℝ => t*(1-t) * f t) = fun t => t^1*f t - t^2*f t := by
    funext t;ring
  rw [TB,he]
  exact avg_sub ((continuous_id.pow _).mul hf) ((continuous_id.pow _).mul hf)

theorem cubeB_eq (hf : Continuous f) :
    cubeB f = moment f 0 - 3*moment f 1 + 3*moment f 2 - moment f 3 := by
  have h (n : ℕ) : Continuous (fun t => t^n*f t) := (continuous_id.pow _).mul hf
  have h' (n : ℕ) : Continuous (fun t => 3*(t^n*f t)) := continuous_const.mul (h n)
  have hc : Continuous (fun t => t^0*f t - 3*(t^1*f t)) := (h 0).sub (h' 1)
  have he : (fun t : ℝ => (1-t)^3*f t) = fun t =>
      t^0*f t - 3*(t^1*f t) + 3*(t^2*f t) - t^3*f t := by funext t;ring
  have hd : Continuous (fun t => t^0*f t - 3*(t^1*f t) + 3*(t^2*f t)) := hc.add (h' 2)
  rw [cubeB,he,avg_sub hd (h 3),avg_add hc (h' 2),
    avg_sub (h 0) (h' 1),avg_left,avg_left]
  rfl

theorem mono_estimates {x : ℝ} (hx : 0 ≤ x) :
    6 * (x+3)⁻¹ - 2*(x+2)⁻¹ ≤ 1 ∧
    (x+1)⁻¹ - (x+2)⁻¹ ≤ 3 * ((x+2)⁻¹ - (x+3)⁻¹) ∧
    2 * ((x+1)⁻¹ - (x+2)⁻¹) ≤ 3*(x+3)⁻¹ ∧
    2 * ((x+1)⁻¹ - 3*(x+2)⁻¹ + 3*(x+3)⁻¹ - (x+4)⁻¹) ≤ (x+1)⁻¹ - (x+2)⁻¹ := by
  have h₁ : 0 < x+1 := by positivity
  have h₂ : 0 < x+2 := by positivity
  have h₃ : 0 < x+3 := by positivity
  have h₄ : 0 < x+4 := by positivity
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> linarith only [hx,sq_nonneg x]

theorem estimates (hf : PolyNN f) :
    6*TT f - 2*T f ≤ f 1 ∧ B f ≤ 3*TB f ∧ 2*B f ≤ 3*TT f ∧ 2*cubeB f ≤ B f := by
  rw [T_eq,B_eq hf.cont,TB_eq hf.cont,cubeB_eq hf.cont]
  change 6*moment f 2 - 2*moment f 1 ≤ f 1 ∧ _ ∧ 2*_ ≤ 3*moment f 2 ∧ _
  induction hf with
  | @mono a ha m =>
    have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mono_estimates hm
    simp only [moment_mono,one_pow,mul_one,Nat.cast_zero,Nat.cast_one,add_zero,
      Nat.cast_ofNat,show (m:ℝ)+1+1=m+2 by ring,show (m:ℝ)+2+1=m+3 by ring,
      show (m:ℝ)+3+1=m+4 by ring]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left h₁ ha],
      by linarith only [mul_le_mul_of_nonneg_left h₂ ha],
      by linarith only [mul_le_mul_of_nonneg_left h₃ ha],
      by linarith only [mul_le_mul_of_nonneg_left h₄ ha]⟩
  | add h g ih jh =>
    simp only [moment_add h.cont g.cont]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    obtain ⟨g₁,g₂,g₃,g₄⟩ := jh
    exact ⟨by linarith only [h₁,g₁],by linarith only [h₂,g₂],
      by linarith only [h₃,g₃],by linarith only [h₄,g₄]⟩

end Votes.Caps
#print axioms Votes.Caps.estimates

