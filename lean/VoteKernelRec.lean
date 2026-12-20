import VoteAtomWindow

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

def kern (j : ℕ) (v t : ℝ) := 1 / weightK v t ^ j
def periodK (j : ℕ) (v : ℝ) := ∫ t in (0:ℝ)..2*π, kern j v t

theorem kern_cont (j : ℕ) {v : ℝ} (hv : 0 ≤ v) : Continuous (kern j v) := by
  have hc : Continuous (weightK v) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_cos))
  exact continuous_const.div (hc.pow _) (fun t => pow_ne_zero _ (weightK_pos hv t).ne')

theorem weightK_deriv (v t : ℝ) : HasDerivAt (weightK v) (v*sin t) t := by
  have h := (((hasDerivAt_cos t).const_sub 1).const_mul v).const_add 1
  simp only [neg_neg] at h
  exact h

theorem kern_deriv {v : ℝ} (hv : 0 ≤ v) (t : ℝ) (j : ℕ) :
    HasDerivAt (fun x => v*sin x/weightK v x^(j+1))
     (((j:ℝ)+1)*(1+2*v)*kern (j+2) v t -
       (2*(j:ℝ)+1)*(1+v)*kern (j+1) v t + (j:ℝ)*kern j v t) t := by
  have hp := weightK_pos hv t
  have h := ((hasDerivAt_sin t).const_mul v).div ((weightK_deriv v t).pow (j+1))
    (show (weightK v ^ (j+1)) t ≠ 0 from pow_ne_zero _ hp.ne')
  convert! h using 1
  simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,kern,
    pow_succ]
  have hp' : 0 < weightK v t ^ j := pow_pos hp _
  field_simp
  unfold weightK
  linarith only [congrArg (fun q : ℝ => (j+1:ℝ)*v^2*q) (sin_sq_add_cos_sq t)]

theorem kernel_recurrence {v : ℝ} (hv : 0 ≤ v) (j : ℕ) :
    ((j:ℝ)+1)*(1+2*v)*periodK (j+2) v -
      (2*(j:ℝ)+1)*(1+v)*periodK (j+1) v + (j:ℝ)*periodK j v = 0 := by
  have hs (z : ℝ) (i : ℕ) : IntervalIntegrable (fun t => z*kern i v t)
      MeasureTheory.volume 0 (2*π) :=
    (continuous_const.mul (kern_cont i hv)).intervalIntegrable _ _
  have h := integral_eq_sub_of_hasDerivAt (fun t _ => kern_deriv hv t j)
    (((hs _ _).sub (hs _ _)).add (hs _ _))
  rw [integral_add ((hs _ _).sub (hs _ _)) (hs _ _),integral_sub (hs _ _) (hs _ _)] at h
  simp only [integral_const_mul,sin_two_pi,sin_zero,mul_zero,zero_div,sub_zero] at h
  exact h

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.kernel_recurrence

