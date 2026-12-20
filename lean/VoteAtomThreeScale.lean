import VoteKernelTenth

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

theorem binomial_tenth (n k : ℕ) {v : ℝ} (hs : 15 ≤ varianceB n v) :
    bernoulliAtom n v k * √(varianceB n v) ≤ 42/100 := by
  let w := varianceB n v/10
  have hw : 3/2 ≤ w := by unfold w;linarith
  have h₀ : 0 ≤ w := by linarith only [hw]
  have he : 10*w = varianceB n v := by unfold w;ring
  have hi : (∫ t in (0:ℝ)..2*π, ‖binWave n k v t‖) ≤ periodK 10 w := by
    apply integral_mono_on (by positivity) ((binWave_cont n k v).norm.intervalIntegrable _ _)
      ((kern_cont 10 h₀).intervalIntegrable _ _)
    intro t _
    apply (bin_envelope n k v t).trans
    have h := exp_kern h₀ 10 t
    rw [show ((10:ℕ):ℝ) = 10 by norm_num,he] at h
    exact h
  have hh := tenth_period_bound hw
  rw [he] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*π)
  linarith only [hh,mul_le_mul_of_nonneg_left ((atom_integral n k v).trans hi)
    (sqrt_nonneg (varianceB n v))]

theorem three_scale {v : ℝ} (hr : 0 ≤ r) (ha : r ≤ v) (hb : r+3*v = 1)
    (hl : 83 ≤ n) :
    15 ≤ varianceB n v ∧
      (42/100)*(1+2*(161/200*√(n:ℝ))*r) ≤ (1-r-v)*√(varianceB n v) := by
  have h₀ : 1/4 ≤ v := by linarith
  have h₁ : v ≤ 1/3 := by linarith
  have h₂ : 3/16 ≤ v*(1-v) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h₀) (by linarith : 0 ≤ 3/4-v)]
  have h : (83:ℝ) ≤ n := by exact_mod_cast hl
  have hx : 91/10 ≤ √(n:ℝ) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (Nat.cast_nonneg _)]
    linarith only [h]
  have hy : 432/1000 ≤ √(v*(1-v)) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by linarith : 0 ≤ v*(1-v))]
    linarith only [h₂]
  have hz : 1/2 ≤ 1-r-v := by linarith
  have ht := mul_le_mul hz hy (by norm_num) (by linarith)
  rw [varianceB,mul_assoc]
  constructor
  · linarith only [mul_le_mul h h₂ (by norm_num) (Nat.cast_nonneg (α:=ℝ) n)]
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  have hh : r ≤ 1/4 := by linarith
  linarith only [hx,mul_le_mul_of_nonneg_left ht (sqrt_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left hh (sqrt_nonneg (n:ℝ))]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.binomial_tenth
#print axioms Votes.Phase.Sparse.three_scale

