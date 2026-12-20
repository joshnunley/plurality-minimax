import VoteAtomFortySeven

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

theorem four_geometry {v : ℝ} (hv : 1/9 ≤ v) (hr : 0 ≤ r) (ha : r ≤ v)
    (hb : r+4*v ≤ 1) :
    8/81 ≤ v*(1-v) ∧ 6/25 ≤ (1-r-v)*√(v*(1-v)) := by
  have h₀ : 8/81 ≤ v*(1-v) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 8/9-v by linarith)]
  refine ⟨h₀,?_⟩
  have hn : 0 ≤ v*(1-v) := by linarith only [h₀]
  rcases le_total v (1/5) with h|h
  · have hu : v*(1-v) ≤ 4/25 := by
      linarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 4/5-v)]
    apply le_trans (b:=(1-2*v)*√(v*(1-v)))
    · have h₁ : 0 ≤ 1-2*v := by linarith
      apply le_of_sq_le_sq _ (mul_nonneg h₁ (sqrt_nonneg _))
      rw [mul_pow,sq_sqrt hn]
      linarith only [mul_nonneg (by linarith : 0 ≤ v*(1-v)-9/100) (sub_nonneg.mpr hu)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
  have h₁ : 3/5 ≤ 1-r-v := by linarith
  have h₂ : 2/5 ≤ √(v*(1-v)) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt hn]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 4/5-v)]
  exact (by norm_num : (6:ℝ)/25 = 3/5*(2/5)).trans_le
    (mul_le_mul h₁ h₂ (by norm_num) (by linarith))

theorem four_scale {v : ℝ} (hv : 1/9 ≤ v) (hr : 0 ≤ r) (ha : r ≤ v)
    (hb : r+4*v ≤ 1) (hl : 83 ≤ n) :
    8 ≤ varianceB n v ∧
      (47/100)*(1+2*√(n:ℝ)*r) ≤ (1-r-v)*√(varianceB n v) := by
  obtain ⟨h₀,h₁⟩ := four_geometry hv hr ha hb
  have h : (83:ℝ) ≤ n := by exact_mod_cast hl
  have hx : 91/10 ≤ √(n:ℝ) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (Nat.cast_nonneg _)]
    linarith only [h]
  rw [varianceB,mul_assoc]
  constructor
  · linarith only [mul_le_mul h h₀ (by norm_num) (Nat.cast_nonneg (α:=ℝ) n)]
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  have hz : r ≤ 1/5 := by linarith
  linarith only [hx,mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left hz (sqrt_nonneg (n:ℝ))]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.four_geometry
#print axioms Votes.Phase.Sparse.four_scale

