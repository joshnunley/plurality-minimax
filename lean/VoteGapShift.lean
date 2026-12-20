import VoteGapProduct

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

theorem shifted_period (j : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    (∫ t in (0:ℝ)..2*π, kern j v (t+π)) = periodK j v := by
  have ha := kern_cont j hv
  have he : (∫ t in (0:ℝ)..π, kern j v t) = ∫ t in 2*π..2*π+π, kern j v t := by
    have h := integral_comp_add_right (a:=0) (b:=π) (kern j v) (2*π)
    simp only [kern,weightK,cos_add_two_pi,zero_add,add_comm π (2*π)] at h
    exact h
  rw [integral_comp_add_right,zero_add,periodK]
  rw [←integral_add_adjacent_intervals (ha.intervalIntegrable π (2*π))
    (ha.intervalIntegrable (2*π) (2*π+π)),←he]
  rw [add_comm,integral_add_adjacent_intervals (ha.intervalIntegrable _ _) (ha.intervalIntegrable _ _)]

theorem gap_decay {v : ℝ} (hv : 0 ≤ v) (n : ℕ) (t : ℝ) :
    exp (-(2*v*(1-cos t)))^n ≤ kern 10 ((n:ℝ)*2*v/10) t := by
  rw [←exp_nat_mul]
  have h := exp_kern (v:=(n:ℝ)*2*v/10) (by positivity) 10 t
  apply le_trans _ h
  exact le_of_eq (congrArg Real.exp (by push_cast;ring))

theorem gap_envelope {v : ℝ} (hv : 1/4 ≤ v) (hu : v ≤ 1/2) (n : ℕ) (t : ℝ) :
    |1-2*v*(1-cos t)|^n ≤ kern 10 ((n:ℝ)*2*v/10) t +
      (4*v-1)^n*kern 10 ((n:ℝ)*2*v/10) (t+π) := by
  have hv' : 0 ≤ v := by linarith
  have ha : 0 ≤ 4*v-1 := by linarith
  have hb := gap_decay hv' n t
  have hc := gap_decay hv' n (t+π)
  rcases le_total 0 (1-2*v*(1-cos t)) with hx|hx
  · rw [abs_of_nonneg hx]
    apply le_trans _ (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg ha n) ((pow_nonneg (exp_pos _).le _).trans hc)))
    exact (pow_le_pow_left₀ hx (by linarith only [add_one_le_exp (-(2*v*(1-cos t)))]) n).trans hb
  rw [abs_of_nonpos hx]
  apply le_trans _ (le_add_of_nonneg_left ((pow_nonneg (exp_pos _).le _).trans hb))
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (pow_nonneg ha _))
  rw [←mul_pow]
  apply pow_le_pow_left₀ (neg_nonneg.mpr hx)
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(2*v*(1-cos (t+π))))) ha
  have hs := mul_nonneg (show 0 ≤ 1-(4*v-1) by linarith)
    (mul_nonneg (by positivity : 0 ≤ 2*v) (sub_nonneg.mpr (cos_le_one (t+π))))
  rw [cos_add_pi] at hs he ⊢
  linarith only [he,hs]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.shifted_period
#print axioms Votes.Phase.Sparse.gap_envelope

