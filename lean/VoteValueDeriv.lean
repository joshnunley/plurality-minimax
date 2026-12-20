import VoteRegroup

open Finset Function
noncomputable section
namespace Votes.Caps

variable {k : ℕ} {x r y : ℝ}

theorem row_deriv (hx : 0 < x) (hr : 0 < r) (hk : 1 ≤ k) :
    HasDerivAt (fun z => row z r k) (k/x * row x r k) x := by
  cases k with
  | zero => omega
  | succ m =>
    refine ((((hasDerivAt_id' x).div_const r).pow (m+1)).div_const
      (((m+1).factorial:ℝ)^3)).congr_deriv ?_
    rw [row,pow_succ (x/r),Nat.add_sub_cancel]
    field_simp

namespace Boxes
variable {A : Type} (q : Boxes A) {g : ℕ}

theorem Z_deriv (hx : 0 < x) (hr : 0 < r) (hk : 1 ≤ k) (g : ℕ) :
    HasDerivAt (fun z => q.Z z r k g) (q.Zdot x r k g / x) x := by
  have hc : HasDerivAt (fun z => (k:ℝ)/z) ((0*x-k*1)/x^2) x :=
    (hasDerivAt_const x (k:ℝ)).div (hasDerivAt_id' x) hx.ne'
  have ht := (hc.mul_const (q.join k g)).const_add (q.hit k g)
  refine (((row_deriv hx hr hk).mul_const (fall k g)).mul ht).congr_deriv ?_
  rw [Zdot]
  field_simp
  ring

def value (r y x : ℝ) :=
  ∑ k ∈ Icc 1 q.n, ∑ g ∈ range (q.n+1), y^g * q.Z x r k g

def dotValue (r y x : ℝ) :=
  ∑ k ∈ Icc 1 q.n, ∑ g ∈ range (q.n+1), y^g * q.Zdot x r k g

theorem value_deriv (hx : 0 < x) (hr : 0 < r) (y : ℝ) :
    HasDerivAt (q.value r y) (q.dotValue r y x / x) x := by
  unfold value dotValue
  simp_rw [Finset.sum_div,mul_div_assoc]
  exact HasDerivAt.fun_sum (A:=fun k z => ∑ g ∈ range (q.n+1), y^g * q.Z z r k g)
    fun k hk => HasDerivAt.fun_sum (A:=fun g z => y^g * q.Z z r k g)
      fun g _ => (q.Z_deriv hx hr (mem_Icc.mp hk).1 g).const_mul _

theorem Z_nn (hx : 1 ≤ x) (hr : 1 ≤ r) (k g : ℕ) : 0 ≤ q.Z x r k g :=
  mul_nonneg (mul_nonneg (row_nonneg hx hr _) (fall_nn _ _))
    (add_nonneg (q.hit_nn _ _) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hx))
      (q.join_nn _ _)))

theorem value_nn (hx : 1 ≤ x) (hr : 1 ≤ r) (hy : 0 ≤ y) : 0 ≤ q.value r y x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hy _) (q.Z_nn hx hr _ _)

theorem dot_nn (hx : 1 ≤ x) (hr : 1 ≤ r) (hy : 0 ≤ y) : 0 ≤ q.dotValue r y x := by
  refine sum_nonneg fun k hk => sum_nonneg fun g _ => mul_nonneg (pow_nonneg hy _) ?_
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
  exact mul_nonneg (mul_nonneg (row_nonneg hx hr _) (fall_nn _ _))
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (q.hit_nn _ _))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hk') (div_nonneg (Nat.cast_nonneg _)
        (zero_le_one.trans hx))) (q.join_nn _ _)))
end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.value_deriv

