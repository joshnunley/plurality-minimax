import VoteValueDeriv

open Finset Function
noncomputable section
namespace Votes.Caps

namespace Boxes
variable {A : Type} (q : Boxes A) {x z y r : ℝ}

theorem det_formula (x r : ℝ) :
    q.dotValue r r x * q.value r 1 x - q.dotValue r 1 x * q.value r r x =
    ∑ k ∈ Icc 1 q.n, ∑ l ∈ Icc 1 q.n, q.detRow x r k l := by
  simp only [dotValue,value,one_pow,one_mul,sum_mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ =>
    sum_congr rfl fun g _ => sum_congr rfl fun w _ => ?_
  ring

theorem value_mono (hx : 1 ≤ x) (hr : 1 ≤ r) (hy : 0 ≤ y) (hxz : x ≤ z) :
    q.value r y x ≤ q.value r y z := by
  have hd (u : ℝ) (hu : u ∈ Set.Icc x z) :=
    q.value_deriv (zero_lt_one.trans_le (hx.trans hu.1)) (zero_lt_one.trans_le hr) y
  have hm : MonotoneOn (q.value r y) (Set.Icc x z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    · exact fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    intro u hu
    have ht := (interior_subset hu : u ∈ Set.Icc x z)
    rw [(hd u ht).deriv]
    exact div_nonneg (q.dot_nn (hx.trans ht.1) hr hy) ((zero_le_one.trans hx).trans ht.1)
  exact hm (Set.left_mem_Icc.mpr hxz) (Set.right_mem_Icc.mpr hxz) hxz

theorem value_zero (hx : 1 ≤ x) (hr : 1 ≤ r) (he : q.value r 1 x = 0) (y : ℝ) :
    q.value r y x = 0 := by
  simp only [value,one_pow,one_mul] at he
  have hk := (sum_eq_zero_iff_of_nonneg (s:=Icc 1 q.n)
    (fun k _ => sum_nonneg (s:=range (q.n+1)) fun g _ => q.Z_nn hx hr k g)).mp he
  refine sum_eq_zero fun k hkm => sum_eq_zero fun g hgm => ?_
  rw [(sum_eq_zero_iff_of_nonneg (fun g _ => q.Z_nn hx hr k g)).mp (hk k hkm) g hgm,mul_zero]

theorem value_cross (hx : 1 ≤ x) (hr : 1 ≤ r) (hxz : x ≤ z) :
    q.value r r x * q.value r 1 z ≤ q.value r 1 x * q.value r r z := by
  rcases (q.value_nn hx hr zero_le_one).eq_or_lt with he | hp
  · rw [q.value_zero hx hr he.symm r,←he,zero_mul,zero_mul]
  let F := fun u => q.value r r u / q.value r 1 u
  have hv (u : ℝ) (hu : u ∈ Set.Icc x z) := hp.trans_le (q.value_mono hx hr zero_le_one hu.1)
  have hd (u : ℝ) (hu : u ∈ Set.Icc x z) :=
    (q.value_deriv (zero_lt_one.trans_le (hx.trans hu.1)) (zero_lt_one.trans_le hr) r).div
      (q.value_deriv (zero_lt_one.trans_le (hx.trans hu.1)) (zero_lt_one.trans_le hr) 1)
      (hv u hu).ne'
  have hm : MonotoneOn F (Set.Icc x z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    · exact fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    intro u hu
    have ht := (interior_subset hu : u ∈ Set.Icc x z)
    rw [(hd u ht).deriv]
    refine div_nonneg ?_ (sq_nonneg _)
    rw [div_mul_eq_mul_div,←mul_div_assoc,←sub_div,mul_comm (q.value r r u),q.det_formula]
    exact div_nonneg (q.det_nonneg (hx.trans ht.1) hr) ((zero_le_one.trans hx).trans ht.1)
  exact (div_le_div_iff₀ hp (hv z (Set.right_mem_Icc.mpr hxz))).mp
    (hm (Set.left_mem_Icc.mpr hxz) (Set.right_mem_Icc.mpr hxz) hxz) |>.trans_eq (mul_comm _ _)

end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.value_cross

