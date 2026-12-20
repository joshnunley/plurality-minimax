import VoteForceTests

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

def traceR (r t : ℝ) := r - t*(r*(1-r))

theorem trace_part (r : ℝ) (u : Bool) :
    HasDerivAt (fun t => if u then 1-traceR r t else traceR r t)
      (((if u then 1 else 0)-(1-r))*(if u then 1-r else r)) 0 := by
  have h : HasDerivAt (traceR r) (-(r*(1-r))) 0 := by
    simpa only [one_mul,traceR] using!
      (((hasDerivAt_id' (0 : ℝ)).mul_const (r*(1-r))).const_sub r)
  cases u
  · exact h.congr_deriv (by simp;ring)
  exact (h.const_sub 1).congr_deriv (by simp)

theorem trace_coeff (r : ℝ) (s : Fin n → Bool) :
    HasDerivAt (fun t => coeff (traceR r t) s)
      (coeff r s * (times s-(1-r)*n)) 0 := by
  let f := fun (i : Fin n) (t : ℝ) => if s i then 1-traceR r t else traceR r t
  let w := fun i => (if s i then (1:ℝ) else 0)-(1-r)
  let g := fun i => if s i then 1-r else r
  have h : ∀ i ∈ (univ : Finset (Fin n)), HasDerivAt (f i) (w i * g i) 0 :=
    fun i _ => trace_part r (s i)
  refine (HasDerivAt.fun_finsetProd (u:=univ) (f:=f) (f':=fun i => w i * g i) h).congr_deriv ?_
  have he : times s-(1-r)*n = ∑ i, w i := by
    simp only [w,sum_sub_distrib,times,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [he,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hf (j : Fin n) : f j 0 = g j := by simp [f,traceR,g]
  simp only [smul_eq_mul,hf]
  have hc : coeff r s = g i * ∏ j ∈ univ.erase i, g j :=
    (mul_prod_erase _ g (mem_univ i)).symm
  rw [hc]
  ring

omit [Nontrivial A] in
theorem trace_shift {q : Dist A} (hq : q.val = mix a r p.val) (t : ℝ) :
    mix a (traceR r t) p.val = shift q (toward q a) (t*(1-r)) := by
  funext j
  simp only [shift,toward,hq,mix,traceR]
  ring

end Votes.Phase.Force
#print axioms Votes.Phase.Force.trace_coeff
#print axioms Votes.Phase.Force.trace_shift

