import VoteAtomThree

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

def gapWave (p : Dist A) (a b : A) (n k : ℕ) (t : ℝ) :=
  ∑ x : Sample A n, (mass p.val x:ℂ) * wave (count x b) (count x a+k) t

def gapLaw (p : Dist A) (a b : A) (n k : ℕ) :=
  ∑ x : Sample A n, if count x b = count x a+k then mass p.val x else 0

omit [Nontrivial A] in
theorem gapWave_cont (p : Dist A) (a b : A) (n k : ℕ) : Continuous (gapWave p a b n k) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (wave_cont _ _)

omit [Nontrivial A] in
theorem gapWave_int (p : Dist A) (a b : A) (n k : ℕ) :
    (∫ t in (0:ℝ)..2*π, gapWave p a b n k t) =
    (gapLaw p a b n k:ℂ) * ((2*π:ℝ):ℂ) := by
  unfold gapWave gapLaw
  rw [integral_finsetSum (f:=fun (x : Sample A n) t =>
    (mass p.val x:ℂ) * wave (count x b) (count x a+k) t) (fun i _ => (continuous_const.mul
    (wave_cont _ _)).intervalIntegrable _ _),Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_const_mul,wave_int]
  split_ifs <;> simp

theorem atom_le_gap (p : Dist A) (a b : A) (n k : ℕ) :
    At (winMass (l:=n) p a b 0) (gap a b) k ≤ gapLaw p a b n k := by
  refine sum_le_sum fun x _ => ?_
  by_cases hh : (plurality x).val b = 0
  · simp only [winMass,boosted_zero,hh,mul_zero,ite_self]
    split <;> first | exact le_rfl | exact mass_nn _ _
  have h₁ := plurality_top x b hh
  have h₂ := count_le x a
  have hx : gap a b x = k ↔ count x b = count x a + k := by unfold gap;omega
  simp only [winMass,boosted_zero,hx]
  split
  · exact mul_le_of_le_one_right (mass_nn _ _) (dist_le_one _ _)
  exact le_rfl

theorem gap_upper (p : Dist A) (a b : A) (n k : ℕ) :
    At (winMass (l:=n) p a b 0) (gap a b) k * (2*π) ≤
      ∫ t in (0:ℝ)..2*π, ‖gapWave p a b n k t‖ := by
  apply (mul_le_mul_of_nonneg_right (atom_le_gap p a b n k) (by positivity : 0 ≤ 2*π)).trans
  apply le_trans _ (norm_integral_le_integral_norm (f:=gapWave p a b n k)
    (μ:=MeasureTheory.volume) (by positivity : (0:ℝ) ≤ 2*π))
  rw [gapWave_int,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
  exact le_abs_self _

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.gapWave_int
#print axioms Votes.Phase.Sparse.gap_upper

