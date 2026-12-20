import VoteTailMedian

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

open Real

theorem ample_field (hm : 33 ≤ Fintype.card A) (hn : 83 ≤ n) :
    17/20*n ≤ (n:ℝ) - maxMean (uniform A) n := by
  have hu : u A ≤ 1/33 := by
    rw [u,one_div]
    exact inv_anti₀ (by norm_num) (by unfold size;exact_mod_cast hm)
  have ht := tangent_slope A n 9
  change 2*9*(maxMean (uniform A) n - (n:ℝ)*u A) ≤ _ at ht
  have hv : 83 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [ht,hv,u_pos A,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) n)]

theorem cap_exp_bound (hm : r ≤ (m:ℝ)*x) (hr : 0 ≤ r) (hx : x ≤ 1) :
    (1-x)^m ≤ ((1+r/32)^32)⁻¹ := by
  have h₀ : 1-x ≤ exp (-x) := by linarith only [add_one_le_exp (-x)]
  apply le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hx) h₀ m)
  rw [←exp_nat_mul,mul_neg,exp_neg]
  apply inv_anti₀ (by positivity)
  calc
    _ ≤ exp (r/32)^32 := pow_le_pow_left₀ (by positivity)
      (by linarith only [add_one_le_exp (r/32)]) _
    _ ≤ _ := by rw [←exp_nat_mul,exp_le_exp];push_cast;linarith only [hm]

theorem wide_middle_numeric (hm : 33 ≤ m) (h : 1 ≤ (m:ℝ)*x) (hu : x ≤ 1/2) :
    (1-x)^m ≤ 17/20 * (1-x-49/100) := by
  have hv : 33 ≤ (m:ℝ) := by exact_mod_cast hm
  have hx : x ≤ 1 := by linarith
  rcases le_total x (6/100) with h₁|h₁
  · apply le_trans (cap_exp_bound h zero_le_one hx)
    norm_num
    linarith only [h₁]
  rcases le_total x (1/4) with h₂|h₂
  · have he : 198/100 ≤ (m:ℝ)*x := by nlinarith
    apply le_trans (cap_exp_bound he (by norm_num) hx)
    norm_num
    linarith only [h₂]
  have he : 8 ≤ (m:ℝ)*x := by nlinarith
  apply le_trans (cap_exp_bound he (by norm_num) hx)
  norm_num
  linarith only [hu]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.ample_field
#print axioms Votes.Phase.Sparse.wide_middle_numeric

