import VoteDiluteDerivative

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


theorem dilute_weight_formula (A : Type) [Fintype A] [Nonempty A] (n : ℕ) (z : ℝ) :
    diluteWeight A n z = (1-u A)^2 * (size A/(size A - 1 + z))^(n+2) := by
  have hh := (size_pos A).ne'
  rw [diluteWeight,div_pow,←mul_div_assoc,pow_add (size A) n,u]
  congr 1
  field_simp

theorem dilute_weight_lower (A : Type) [Fintype A] [Nontrivial A] (n : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (ht : z ≤ 1) :
    (1-u A)^2 * (1 + n*u A*(1-z)) ≤ diluteWeight A n z := by
  have hu := u_pos A
  have hp := dilute_pos A hz
  have h₁ : 1 + u A*(1-z) ≤ size A/(size A - 1 + z) := by
    rw [le_div_iff₀ hp]
    linarith only [size_u A,congrArg (fun v : ℝ => v*z) (size_u A),
      mul_nonneg hu.le (sq_nonneg (1-z))]
  have h₂ : 0 ≤ u A*(1-z) := mul_nonneg hu.le (sub_nonneg.mpr ht)
  rw [dilute_weight_formula]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans _ (pow_le_pow_left₀ (by linarith only [h₂] : 0 ≤ 1 + u A*(1-z)) h₁ (n+2))
  apply le_trans _ (one_add_mul_le_pow (by linarith only [h₂] : -2 ≤ u A*(1-z)) (n+2))
  push_cast
  linarith only [h₂]

theorem name_average_lower (x : Sample A n) {z : ℝ} (hz : 0 ≤ z) :
    1 - n*u A*(1-z) ≤ nameAverage z x := by
  have h (i : A) : 1 + count x i * (z-1) ≤ z^(count x i) := by
    simpa only [add_sub_cancel] using
      one_add_mul_le_pow (by linarith only [hz] : -2 ≤ z-1) (count x i)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) fun i _ => h i) (u_pos A).le)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,←size,←sum_mul,count_total]
  linarith only [size_u A]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.dilute_weight_formula
#print axioms Votes.Phase.Sparse.dilute_weight_lower
#print axioms Votes.Phase.Sparse.name_average_lower

