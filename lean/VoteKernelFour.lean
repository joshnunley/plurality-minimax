import VoteKernelRec

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

theorem period_one {v : ℝ} (hv : 0 ≤ v) :
    √(1+2*v) * periodK 1 v = 2*π := by
  have he : (√(1+2*v))^2 = 1+2*v := sq_sqrt (by positivity)
  have hh : 1 ≤ √(1+2*v) := by nlinarith only [sqrt_nonneg (1+2*v),he,hv]
  have h := kernel_integral hv hh he
  rw [periodK,←integral_const_mul]
  simp only [kern,pow_one,mul_one_div]
  exact h

def fourthNum (v : ℝ) := (1+v)*(2+4*v+5*v^2)

theorem period_four {v : ℝ} (hv : 0 ≤ v) :
    2*(1+2*v)^3*periodK 4 v = fourthNum v*periodK 1 v := by
  have h₀ := kernel_recurrence hv 0
  have h₁ := kernel_recurrence hv 1
  have h₂ := kernel_recurrence hv 2
  norm_num at h₀ h₁ h₂
  have h : 2*(1+2*v)^2*periodK 3 v = (3*(1+v)^2-(1+2*v))*periodK 1 v := by
    linarith only [congrArg (fun y : ℝ => (1+2*v)*y) h₁,
      congrArg (fun y : ℝ => (1+v)*y) h₀]
  unfold fourthNum
  linarith only [congrArg (fun y : ℝ => (1+2*v)^2*y) h₂,
    congrArg (fun y : ℝ => (1+v)*y) h,congrArg (fun y : ℝ => (1+2*v)*y) h₀]

theorem fourth_scalar {v : ℝ} (hv : 2 ≤ v) :
    √(4*v)*fourthNum v ≤ (47/100)* (2*(1+2*v)^3 * √(1+2*v)) := by
  have h₀ : 0 ≤ v := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity : 0 ≤ 4*v),mul_pow (47/100:ℝ),mul_pow,
    sq_sqrt (by positivity : 0 ≤ 1+2*v)]
  apply sub_nonneg.mp
  obtain ⟨w,hw,rfl⟩ := exists_nonneg_add_of_le hv
  unfold fourthNum
  ring_nf
  positivity

theorem fourth_period_bound {v : ℝ} (hv : 2 ≤ v) :
    √(4*v)*periodK 4 v ≤ (47/100)*(2*π) := by
  have h₀ : 0 ≤ v := by linarith
  have hp : 0 ≤ periodK 1 v := nonneg_of_mul_nonneg_right
    ((period_one h₀).symm ▸ (by positivity : (0:ℝ) ≤ 2*π)) (by positivity)
  have hh := mul_le_mul_of_nonneg_right (fourth_scalar hv) hp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(1+2*v)^3)
  linarith only [hh,congrArg (fun t : ℝ => √(4*v)*t) (period_four h₀),
    congrArg (fun t : ℝ => (1+2*v)^3*t) (period_one h₀)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.period_four
#print axioms Votes.Phase.Sparse.fourth_period_bound

