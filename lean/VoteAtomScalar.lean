import VoteAtomBernoulli

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

open Real

theorem scalar_nine {v r x : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1/9)
    (hrv : r ≤ v) (hx : 8 ≤ x) :
    1+2*x*r ≤ (1-r-v)*√(1+2*x^2*v*(1-v)) := by
  have hx' : 0 ≤ x := by linarith
  have h₀ : 0 ≤ 1-2*v := by linarith
  have h₁ : 9/32 ≤ 1-7*v+8*v^2-4*v^3 := by
    have ha : 6-8*v-8/9+4*v^2+4*v/9+4/81 ≥ 0 := by
      linarith only [hv,hu,sq_nonneg v]
    linarith only [hu,mul_nonneg (sub_nonneg.mpr hu) ha]
  have h₂ : 0 ≤ 2*x^2*(1-7*v+8*v^2-4*v^3)-4*x-4+4*v := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg x),hv,hx,sq_nonneg (x-8)]
  have hm : 0 ≤ 1+2*x^2*v*(1-v) := by
    have hz : 0 ≤ 1-v := by linarith
    positivity
  apply le_trans (b:=1+2*x*v)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrv (by positivity))
  apply le_trans (b:=(1-2*v)*√(1+2*x^2*v*(1-v)))
  · apply le_of_sq_le_sq _ (mul_nonneg h₀ (sqrt_nonneg _))
    rw [mul_pow,sq_sqrt hm]
    linarith only [mul_nonneg hv h₂]
  exact mul_le_mul_of_nonneg_right (by linarith only [hrv]) (sqrt_nonneg _)

theorem sample_scale (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hl : 0 < l) (hn : l ≤ n) :
    1 ≤ ((n:ℝ)*cutoff A n/l)*√(l:ℝ) := by
  have hv : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hx : 1 ≤ cutoff A l * √(l:ℝ) := by
    rw [cutoff,div_mul_eq_mul_div,le_div_iff₀ (slope_pos hl)]
    have h := tangent_slope A l √(l:ℝ)
    rw [sq_sqrt hv.le] at h
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hv)
    have he := congrArg (fun z : ℝ => z*(1-u A)) (Real.mul_self_sqrt hv.le)
    linarith only [he,h]
  exact hx.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ hv).mpr
    ((mul_comm _ _).trans_le (cutoff_subsample A hl hn))) (sqrt_nonneg _))

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.scalar_nine
#print axioms Votes.Phase.Sparse.sample_scale

