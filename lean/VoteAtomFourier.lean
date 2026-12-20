import VoteAtomBin

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

def wave (h k : ℕ) (t : ℝ) := Complex.exp (((h:ℂ)-k) * Complex.I * t)

theorem wave_cont (h k : ℕ) : Continuous (wave h k) :=
  (continuous_const.mul Complex.continuous_ofReal).cexp

theorem wave_int (h k : ℕ) :
    (∫ t in (0:ℝ)..2*π, wave h k t) = if h=k then ((2*π:ℝ):ℂ) else 0 := by
  by_cases he : h=k
  · subst h
    simp [wave,integral_const]
  rw [if_neg he]
  have h₁ : ((h:ℂ) - k)*Complex.I ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he)) Complex.I_ne_zero
  unfold wave
  rw [integral_exp_mul_complex h₁]
  have h₂ : ((h:ℂ)-k)*Complex.I*((2*π:ℝ):ℂ) =
      (((h:ℤ)-k:ℤ):ℂ)*(2*(π:ℂ)*Complex.I) := by push_cast;ring
  rw [h₂,Complex.exp_int_mul_two_pi_mul_I]
  simp

def binWave (n k : ℕ) (v t : ℝ) :=
  ∑ s : Fin n → Bool, (coeff (1-v) s:ℂ) * wave (hits s) k t

theorem binWave_cont (n k : ℕ) (v : ℝ) : Continuous (binWave n k v) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (wave_cont _ _)

theorem binWave_int (n k : ℕ) (v : ℝ) :
    (∫ t in (0:ℝ)..2*π, binWave n k v t) =
    (bernoulliAtom n v k:ℂ) * ((2*π:ℝ):ℂ) := by
  unfold binWave bernoulliAtom
  rw [integral_finsetSum (f:=fun (s : Fin n → Bool) t =>
    (coeff (1-v) s:ℂ) * wave (hits s) k t) (fun i _ => (continuous_const.mul
    (wave_cont (hits i) k)).intervalIntegrable _ _),Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_const_mul,wave_int]
  split_ifs <;> simp

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.binWave_int

