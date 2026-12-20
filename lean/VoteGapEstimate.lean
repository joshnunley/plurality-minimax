import VoteGapShift

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

theorem gap_upper_kern (hp : Profile p a b) (hv : 1/4 ≤ p.val a) (hu : p.val a ≤ 1/2)
    (n k : ℕ) :
    At (winMass (l:=n) p a b 0) (gap a b) k * (2*π) ≤
      (1+(4*p.val a-1)^n)*periodK 10 ((n:ℝ)*2*p.val a/10) := by
  let v := p.val a
  let w := (n:ℝ)*2*v/10
  have hv' : 0 ≤ v := p.nn a
  have hw : 0 ≤ w := by unfold w;positivity
  have hi := kern_cont 10 hw
  have hj : Continuous (fun t => (4*v-1)^n*kern 10 w (t+π)) :=
    continuous_const.mul (hi.comp (continuous_id'.add continuous_const))
  apply (gap_upper p a b n k).trans
  apply le_trans (b:=∫ t in (0:ℝ)..2*π, kern 10 w t + (4*v-1)^n*kern 10 w (t+π))
  · apply integral_mono_on (by positivity) ((gapWave_cont p a b n k).norm.intervalIntegrable _ _)
      ((hi.add hj).intervalIntegrable _ _)
    intro t _
    rw [gap_norm p hp.1 hp.2.2.1]
    exact gap_envelope hv hu n t
  rw [integral_add (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    integral_const_mul,shifted_period 10 hw,add_mul,one_mul]
  exact le_rfl

theorem gap_estimate (hp : Profile p a b) (hv : 1/4 ≤ p.val a) (hu : p.val a ≤ 1/2)
    (hn : 83 ≤ n) (k : ℕ) :
    At (winMass (l:=n) p a b 0) (gap a b) k * √((n:ℝ)*2*p.val a) ≤
      (1+(4*p.val a-1)^n)*(42/100) := by
  let w := (n:ℝ)*2*p.val a/10
  have hw : 3/2 ≤ w := by
    have h : (83:ℝ) ≤ n := by exact_mod_cast hn
    unfold w
    linarith only [mul_le_mul h hv (by norm_num) (Nat.cast_nonneg (α:=ℝ) n)]
  have he : 10*w = (n:ℝ)*2*p.val a := by unfold w;ring
  have h₁ := tenth_period_bound hw
  rw [he] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (add_nonneg zero_le_one
    (pow_nonneg (by linarith : 0 ≤ 4*p.val a-1) n))
  have h₃ := mul_le_mul_of_nonneg_left (gap_upper_kern hp hv hu n k)
    (sqrt_nonneg ((n:ℝ)*2*p.val a))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2*π)
  unfold w at h₂
  linarith only [h₂,h₃]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.gap_estimate

