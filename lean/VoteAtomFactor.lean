import VoteAtomFourier

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

def stepWave (v t : ℝ) : ℂ :=
  (1-(v:ℂ)) + (v:ℂ) * Complex.exp ((t:ℂ)*Complex.I)

theorem wave_product (n : ℕ) (v t : ℝ) :
    (∑ s : Fin n → Bool, (coeff (1-v) s:ℂ) *
      Complex.exp ((hits s:ℂ)*((t:ℂ)*Complex.I))) = stepWave v t ^ n := by
  let f := fun (_ : Fin n) (j : Bool) =>
    if j then (v:ℂ) * Complex.exp ((t:ℂ)*Complex.I) else 1-v
  have he (i : Fin n) : ∑ j, f i j = stepWave v t := by simp [stepWave,f,add_comm]
  have hv : (∏ i : Fin n, ∑ j, f i j) = stepWave v t ^ n := by simp only [he,prod_const,card_univ,Fintype.card_fin]
  rw [←hv,Fintype.prod_sum (κ:=fun _ : Fin n => Bool) f]
  refine sum_congr rfl fun s _ => ?_
  have hh : (hits s:ℂ) = ∑ i, if s i then (1:ℂ) else 0 := by rw [sum_boole];rfl
  rw [coeff,Complex.ofReal_prod,hh,sum_mul,Complex.exp_sum,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases s i <;> simp [f]

theorem binWave_factor (n k : ℕ) (v t : ℝ) :
    binWave n k v t = stepWave v t ^ n / Complex.exp ((k:ℂ)*((t:ℂ)*Complex.I)) := by
  rw [←wave_product,sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [wave,show ((hits s:ℂ)-k)*Complex.I*(t:ℂ) =
    (hits s:ℂ)*((t:ℂ)*Complex.I) - k*((t:ℂ)*Complex.I) by ring,
    Complex.exp_sub,mul_div_assoc]

theorem step_wave_norm (v t : ℝ) :
    ‖stepWave v t‖^2 = 1 - 2*v*(1-v)*(1-cos t) := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,stepWave]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  linarith only [congrArg (fun z : ℝ => v^2*z) (sin_sq_add_cos_sq t)]

theorem binWave_norm (n k : ℕ) (v t : ℝ) :
    ‖binWave n k v t‖ = ‖stepWave v t‖^n := by
  rw [binWave_factor,norm_div,norm_pow,Complex.exp_nat_mul,norm_pow,
    Complex.norm_exp_ofReal_mul_I,one_pow,div_one]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.binWave_factor
#print axioms Votes.Phase.Sparse.step_wave_norm
#print axioms Votes.Phase.Sparse.binWave_norm

