import VoteBinaryIntegral

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

theorem moment2_rec (t : ℕ) :
    moment2 (t+1) = ((2*(t:ℝ)+2)*moment2 t)/(2*(t:ℝ)+3) := by
  rw [eq_div_iff (by positivity),mul_comm,moment2_step]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem moment2_base :
    1 ≤ (161/200:ℝ)^2 * (2*20+1) * (moment2 20)^2 := by
  norm_num [moment2_rec,moment2_zero]

theorem moment2_lower {t : ℕ} (ht : 20 ≤ t) :
    1 ≤ (161/200:ℝ)^2 * (2*(t:ℝ)+1) * (moment2 t)^2 := by
  induction ht with
  | refl => exact_mod_cast moment2_base
  | step h ih =>
    rename_i t
    apply ih.trans
    rw [moment2_rec,Nat.cast_succ]
    field_simp
    nlinarith only [sq_nonneg (moment2 t)]

theorem binary_wallis (hm : Fintype.card A = 2) (hn : 41 ≤ n) :
    1 ≤ cutoff A n * (161/200 * √(n:ℝ)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from by omega)
  have hc : cutoff A (j+1) = moment2 (j/2) := by
    rw [cutoff,div_eq_iff (slope_pos (Nat.succ_pos _)).ne',slope_integral hm,Binary.half hm]
    norm_num
  rw [hc]
  have h₀ := moment2_pos (j/2)
  have h₁ := moment2_lower (show 20 ≤ j/2 from by omega)
  have h₂ : (2:ℝ)*(↑(j/2:ℕ):ℝ)+1 ≤ ((j+1:ℕ):ℝ) := by
    exact_mod_cast (show 2*(j/2)+1 ≤ j+1 from by omega)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (moment2 (j/2)))]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.moment2_lower
#print axioms Votes.Phase.Sparse.binary_wallis

