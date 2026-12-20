import VoteCounts
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Filter Topology

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

/-- Signed single-name perturbation. Its total mass is one on the entire real line.
We need nonnegativity only on a neighborhood of zero. -/
def lead (i : A) (h : ℝ) (j : A) := u A + h * ((pure i).val j - u A)

variable [Nonempty A]

theorem lead_total (i : A) (h : ℝ) : ∑ j, lead i h j = 1 := by
  have he : ∑ _ : A, u A = 1 := (uniform A).total
  simp only [lead, sum_add_distrib, ← mul_sum, sum_sub_distrib, Dist.total, he]
  ring

theorem lead_zero (i : A) : lead i 0 = (uniform A).val := by
  funext j
  simp [lead, uniform]

omit [Nonempty A] in
theorem lead_deriv (i j : A) :
    HasDerivAt (fun h => lead i h j) ((pure i).val j - u A) 0 := by
  simpa only [one_mul, lead] using!
    (((hasDerivAt_id' (0 : ℝ)).mul_const ((pure i).val j - u A)).const_add (u A))

theorem lead_valid : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ i j : A, 0 ≤ lead i h j := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have he : 0 < lead i 0 j := by rw [lead_zero]; exact u_pos A
  exact ((lead_deriv i j).continuousAt.eventually_const_lt he).mono fun _ h => h.le

theorem lead_risk (R : Rule A n) (i : A) (d h : ℝ) :
    risk R (lead i h) d i = (d + h) * (1 - law R (lead i h) i) := by
  have he : ∑ j, lead i h j * law R (lead i h) j =
      u A + h * (law R (lead i h) i - u A) := by
    conv_lhs => arg 2; ext j; lhs; unfold lead
    simp only [add_mul, mul_assoc, sub_mul, sum_add_distrib, ← mul_sum,
      sum_sub_distrib, sum_law R _ (lead_total i h), mul_one]
    simp [pure, ite_mul]
  unfold risk
  rw [he]
  have hi : lead i h i = u A + h * (1 - u A) := by simp [lead, pure]
  rw [hi]; ring

theorem mass_deriv (x : Sample A n) (i : A) :
    HasDerivAt (fun h => mass (lead i h) x)
      (mass (uniform A).val x * (size A * count x i - n)) 0 := by
  refine (HasDerivAt.fun_finsetProd (u := univ)
    (f := fun k h => lead i h (x k)) (f' := fun k => (pure i).val (x k) - u A)
    (fun k _ => lead_deriv i (x k))).congr_deriv ?_
  have ht : size A * (count x i : ℝ) - n =
      ∑ k, (size A * (pure i).val (x k) - 1) := by
    rw [cast_count, sum_sub_distrib, ← mul_sum]
    simp [pure, eq_comm]
  rw [ht, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  simp only [lead_zero, smul_eq_mul]
  unfold mass
  rw [← prod_erase_mul univ (fun l => (uniform A).val (x l)) hk, mul_assoc]
  congr 1
  change (pure i).val (x k) - u A = u A * (size A * (pure i).val (x k) - 1)
  rw [mul_sub, ← mul_assoc, mul_comm (u A), size_u, one_mul, mul_one]

def response (R : Rule A n) (h : ℝ) := u A * ∑ i, law R (lead i h) i

theorem response_zero (R : Rule A n) : response R 0 = u A := by
  simp only [response, lead_zero, sum_law R _ (uniform A).total, mul_one]

theorem response_deriv (R : Rule A n) : HasDerivAt (response R) (advantage R) 0 := by
  have hl (i : A) : HasDerivAt (fun h => law R (lead i h) i)
      (∑ x, mass (uniform A).val x * (size A * count x i - n) * (R x).val i) 0 :=
    HasDerivAt.fun_sum (A := fun x h => mass (lead i h) x * (R x).val i)
      fun x _ => (mass_deriv x i).mul_const _
  refine ((HasDerivAt.fun_sum (u := univ) (A := fun i h => law R (lead i h) i)
    (fun i _ => hl i)).const_mul (u A)).congr_deriv ?_
  rw [sum_comm, mul_sum, advantage, unifMean]
  have hconst : (n : ℝ) * u A =
      ∑ x : Sample A n, mass (uniform A).val x * (n * u A) := by
    rw [← sum_mul, sum_mass _ (uniform A).total, one_mul]
  rw [hconst, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have ht (i : A) : mass (uniform A).val x * (size A * count x i - n) * (R x).val i =
      mass (uniform A).val x *
        (size A * ((R x).val i * count x i) - n * (R x).val i) := by ring
  simp_rw [ht, ← mul_sum, sum_sub_distrib, ← mul_sum, Dist.total, mul_one]
  unfold selected
  rw [mul_left_comm (u A), mul_sub (u A), ← mul_assoc (u A), mul_comm (u A), size_u]
  ring

end Votes

#print axioms Votes.mass_deriv
#print axioms Votes.response_deriv
