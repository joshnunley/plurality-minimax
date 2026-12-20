import VoteAtomEstimate

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

theorem varianceB_nn (n : ℕ) {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1) :
    0 ≤ varianceB n v := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hv) (sub_nonneg.mpr hu)

/-- A bound for every atom of a binomial variable from the Fourier
integral and the integral of a rational function of cosine. -/
theorem binomial_atom (n k : ℕ) {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1) :
    bernoulliAtom n v k * √(1+2*varianceB n v) ≤ 1 := by
  let w := varianceB n v
  let h := √(1+2*w)
  have hw := varianceB_nn n hv hu
  have he : h^2 = 1+2*w := sq_sqrt (by unfold w;positivity)
  have hh : 1 ≤ h := by
    have hn : 0 ≤ h := sqrt_nonneg _
    nlinarith only [he,hn,show 0 ≤ w from hw]
  have hc : Continuous (fun t => h/weightK w t) :=
    continuous_const.div (continuous_const.add (continuous_const.mul
      (continuous_const.sub continuous_cos))) (fun t => (weightK_pos hw t).ne')
  have h₁ : (∫ t in (0:ℝ)..2*π, h*‖binWave n k v t‖) ≤
      (∫ t in (0:ℝ)..2*π, h/weightK w t) := by
    apply integral_mono_on (by positivity)
      ((continuous_const.mul (binWave_cont n k v).norm).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
    intro t _
    rw [←mul_one_div h]
    exact mul_le_mul_of_nonneg_left (kernel_bound n k hv hu t) (zero_le_one.trans hh)
  rw [kernel_integral hw hh he,integral_const_mul] at h₁
  have h₂ := (mul_le_mul_of_nonneg_left (atom_integral n k v) (zero_le_one.trans hh)).trans h₁
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*π)
  change bernoulliAtom n v k * h * (2*π) ≤ _
  linarith only [h₂]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.binomial_atom

