import VoteGapEstimate

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

theorem gap_scale {v : ℝ} (hr : 0 ≤ r) (ha : r ≤ v) (hb : r+2*v = 1)
    (hl : 83 ≤ n) :
    (1+(4*v-1)^n)*(42/100)*(1+2*(161/200*√(n:ℝ))*r) ≤ v*√((n:ℝ)*2*v) := by
  have hv : 1/3 ≤ v := by linarith
  have hu : v ≤ 1/2 := by linarith
  have hz : 0 ≤ 4*v-1 := by linarith
  have h : (83:ℝ) ≤ n := by exact_mod_cast hl
  have hx : 91/10 ≤ √(n:ℝ) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (Nat.cast_nonneg _)]
    linarith only [h]
  have hp : 0 ≤ 1+2*(161/200*√(n:ℝ))*r := by positivity
  rw [mul_assoc (n:ℝ),Real.sqrt_mul (Nat.cast_nonneg _)]
  rcases le_total v (5/12) with hv'|hv'
  · have h₀ : (4*v-1)^n ≤ 1/1000 := by
      calc
        _ ≤ (2/3:ℝ)^n := pow_le_pow_left₀ hz (by linarith) _
        _ ≤ (2/3:ℝ)^18 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ _ := by norm_num
    have h₁ : 816/1000 ≤ √(2*v) := by
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      rw [sq_sqrt (by linarith : 0 ≤ 2*v)]
      linarith
    have h₂ := mul_le_mul hv h₁ (by norm_num) (by linarith)
    have h₃ : r ≤ 1/3 := by linarith
    linarith only [hx,mul_le_mul_of_nonneg_right h₀ hp,
      mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg (n:ℝ)),mul_le_mul_of_nonneg_left h₃
      (sqrt_nonneg (n:ℝ))]
  have h₀ : (4*v-1)^n ≤ 1 := pow_le_one₀ hz (by linarith)
  have h₁ : 9/10 ≤ √(2*v) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by linarith : 0 ≤ 2*v)]
    linarith
  have h₂ := mul_le_mul hv' h₁ (by norm_num) (by linarith)
  have h₃ : r ≤ 1/6 := by linarith
  linarith only [hx,mul_le_mul_of_nonneg_right h₀ hp,
    mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg (n:ℝ)),mul_le_mul_of_nonneg_left h₃
    (sqrt_nonneg (n:ℝ))]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.gap_scale

