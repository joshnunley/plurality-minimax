import VoteAtomKernel

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

def varianceB (l : ℕ) (v : ℝ) := (l:ℝ)*v*(1-v)

theorem step_envelope (v t : ℝ) :
    ‖stepWave v t‖ ≤ exp (-(v*(1-v)*(1-cos t))) := by
  let u := v*(1-v)*(1-cos t)
  have he : ‖stepWave v t‖^2 ≤ (exp (-u))^2 := by
    rw [step_wave_norm,sq (exp _),←exp_add]
    apply le_trans _ (add_one_le_exp _)
    unfold u
    exact le_of_eq (by ring)
  exact le_of_sq_le_sq he (exp_pos _).le

theorem bin_envelope (n k : ℕ) (v t : ℝ) :
    ‖binWave n k v t‖ ≤ exp (-(varianceB n v*(1-cos t))) := by
  rw [binWave_norm]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (step_envelope v t) n)
  rw [←exp_nat_mul,varianceB]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem kernel_bound (n k : ℕ) {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1) (t : ℝ) :
    ‖binWave n k v t‖ ≤ 1/weightK (varianceB n v) t := by
  apply (bin_envelope n k v t).trans
  rw [exp_neg,one_div]
  have hw : 0 ≤ varianceB n v := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hv) (sub_nonneg.mpr hu)
  apply inv_anti₀ (weightK_pos hw t)
  unfold weightK
  rw [add_comm]
  exact add_one_le_exp _

theorem atom_integral (n k : ℕ) (v : ℝ) :
    bernoulliAtom n v k * (2*π) ≤ ∫ t in (0:ℝ)..2*π, ‖binWave n k v t‖ := by
  apply le_trans _ (norm_integral_le_integral_norm (f:=binWave n k v)
    (μ:=MeasureTheory.volume) (by positivity : (0:ℝ) ≤ 2*π))
  rw [binWave_int,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
  exact le_abs_self _

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.bin_envelope
#print axioms Votes.Phase.Sparse.kernel_bound
#print axioms Votes.Phase.Sparse.atom_integral

