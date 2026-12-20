import VoteTailTwo

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

open Real

theorem exp_improvement (hx : 0 ≤ x) : 1-x ≤ exp (-(x+x^2/2)) := by
  let F := fun z : ℝ => (1-z)*exp (z+z^2/2)
  have he (z : ℝ) : HasDerivAt F (-z^2*exp (z+z^2/2)) z := by
    have h := hasDerivAt_id' z
    convert! ((h.const_sub 1).mul (h.add (((h.pow 2).div_const 2))).exp) using 1
    simp only [Pi.pow_apply,Pi.add_apply]
    ring
  have hm : AntitoneOn F (Set.Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun u _ => (he u).continuousAt.continuousWithinAt)
    · exact fun u _ => (he u).differentiableAt.differentiableWithinAt
    intro u _
    rw [(he u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (exp_pos _).le
  have hh := hm (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  rw [exp_neg,←one_div,le_div_iff₀ (exp_pos _)]
  simpa [F] using hh

theorem exp_14 : exp (-(1968/1000)) ≤ 14/100 := by
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1968/1000) 11
  norm_num [sum_range_succ,Nat.factorial] at h
  rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
  linarith only [h]

theorem double_field_zero (A : Type) [Fintype A] [Nontrivial A] (hm : 33 ≤ Fintype.card A) :
    (1-u A)^(Fintype.card A*2-2) ≤ 14/100 := by
  have hv : u A ≤ 1/33 := by
    rw [u,one_div]
    exact inv_anti₀ (by norm_num) (by unfold size;exact_mod_cast hm)
  apply le_trans (pow_le_pow_left₀ (sub_nonneg.mpr (u_lt_one A).le)
    (exp_improvement (u_pos A).le) _)
  rw [←exp_nat_mul,Nat.cast_sub (by omega),Nat.cast_mul,←size]
  apply le_trans _ exp_14
  rw [exp_le_exp]
  push_cast
  have he := size_u A
  linarith only [he,congrArg (fun r : ℝ => r*u A) he,hv,
    mul_le_mul hv hv (u_pos _).le (by norm_num)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.exp_improvement
#print axioms Votes.Phase.Sparse.double_field_zero

