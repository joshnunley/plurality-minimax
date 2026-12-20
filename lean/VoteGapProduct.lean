import VoteGapWave

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

def gapTerm (a b j : A) (t : ℝ) :=
  ((if j=b then (1:ℂ) else 0) - (if j=a then (1:ℂ) else 0)) * ((t:ℂ)*Complex.I)

omit [Nontrivial A] [Fintype A] in
theorem gap_sum (x : Sample A n) (a b : A) (t : ℝ) :
    (∑ i, gapTerm a b (x i) t) =
    ((count x b:ℂ)-(count x a:ℂ))*((t:ℂ)*Complex.I) := by
  simp only [gapTerm,←sum_mul,sum_sub_distrib,sum_boole,count]

omit [Nontrivial A] in
theorem gap_step (p : Dist A) (hne : a ≠ b) (he : p.val a = p.val b) (t : ℝ) :
    (∑ i, (p.val i:ℂ)*Complex.exp (gapTerm a b i t)) =
      ((1-2*p.val a*(1-cos t):ℝ):ℂ) := by
  have h (i : A) : (p.val i:ℂ)*Complex.exp (gapTerm a b i t) =
      (p.val i:ℂ) + (if i=b then (p.val a:ℂ)*(Complex.exp ((t:ℂ)*Complex.I)-1) else 0) +
      (if i=a then (p.val a:ℂ)*(Complex.exp (((-t:ℝ):ℂ)*Complex.I)-1) else 0) := by
    by_cases hi : i=b
    · subst i;simp only [gapTerm,if_true,if_neg hne.symm,sub_zero,one_mul,he];ring
    by_cases hi' : i=a
    · subst i;simp only [gapTerm,if_true,if_neg hne,zero_sub,neg_mul,one_mul,
        Complex.ofReal_neg,add_zero];ring
    simp [gapTerm,hi,hi']
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib,←Complex.ofReal_sum,p.total]
  simp only [sum_ite_eq',mem_univ,if_true,Complex.exp_ofReal_mul_I,cos_neg,sin_neg]
  simp only [Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

omit [Nontrivial A] in
theorem gap_power (p : Dist A) (hne : a ≠ b) (he : p.val a = p.val b) (n k : ℕ) (t : ℝ) :
    gapWave p a b n k t =
      ((1-2*p.val a*(1-cos t):ℝ):ℂ)^n / Complex.exp ((k:ℂ)*((t:ℂ)*Complex.I)) := by
  let f := fun (_ : Fin n) (i : A) => (p.val i:ℂ)*Complex.exp (gapTerm a b i t)
  have h : (∏ i, ∑ j, f i j) = ((1-2*p.val a*(1-cos t):ℝ):ℂ)^n := by
    simp only [f,gap_step p hne he,prod_const,card_univ,Fintype.card_fin]
  rw [←h,Fintype.prod_sum (κ:=fun _ : Fin n => A) f,sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp only [f,prod_mul_distrib,←Complex.exp_sum,gap_sum,mass,Complex.ofReal_prod,wave]
  rw [show ((count x b:ℂ)-↑(count x a+k))*Complex.I*(t:ℂ) =
    ((count x b:ℂ)-count x a)*((t:ℂ)*Complex.I) - k*((t:ℂ)*Complex.I) by push_cast;ring,
    Complex.exp_sub,mul_div_assoc]

omit [Nontrivial A] in
theorem gap_norm (p : Dist A) (hne : a ≠ b) (he : p.val a = p.val b) (n k : ℕ) (t : ℝ) :
    ‖gapWave p a b n k t‖ = |1-2*p.val a*(1-cos t)|^n := by
  rw [gap_power p hne he,norm_div,norm_pow,Complex.exp_nat_mul,norm_pow,
    Complex.norm_exp_ofReal_mul_I,one_pow,div_one,Complex.norm_real,Real.norm_eq_abs]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.gap_power
#print axioms Votes.Phase.Sparse.gap_norm

