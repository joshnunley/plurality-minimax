import VoteKernelFour

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

theorem exp_kern {v : ℝ} (hv : 0 ≤ v) (j : ℕ) (t : ℝ) :
    exp (-((j:ℝ)*v*(1-cos t))) ≤ kern j v t := by
  rw [kern,exp_neg,one_div]
  apply inv_anti₀ (pow_pos (weightK_pos hv t) j)
  rw [mul_assoc (j:ℝ),exp_nat_mul]
  apply pow_le_pow_left₀ (weightK_pos hv _).le
  rw [weightK,add_comm]
  exact add_one_le_exp _

theorem binomial_sharp (n k : ℕ) {v : ℝ} (hs : 8 ≤ varianceB n v) :
    bernoulliAtom n v k * √(varianceB n v) ≤ 47/100 := by
  let w := varianceB n v/4
  have hw : 2 ≤ w := by unfold w;linarith
  have h₀ : 0 ≤ w := by linarith only [hw]
  have he : 4*w = varianceB n v := by unfold w;ring
  have hi : (∫ t in (0:ℝ)..2*π, ‖binWave n k v t‖) ≤ periodK 4 w := by
    apply integral_mono_on (by positivity) ((binWave_cont n k v).norm.intervalIntegrable _ _)
      ((kern_cont 4 h₀).intervalIntegrable _ _)
    intro t _
    apply (bin_envelope n k v t).trans
    have h := exp_kern h₀ 4 t
    rw [show ((4:ℕ):ℝ) = 4 by norm_num,he] at h
    exact h
  have hh := fourth_period_bound hw
  rw [he] at hh
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*π)
  linarith only [hh,mul_le_mul_of_nonneg_left ((atom_integral n k v).trans hi)
    (sqrt_nonneg (varianceB n v))]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.exp_kern
#print axioms Votes.Phase.Sparse.binomial_sharp

