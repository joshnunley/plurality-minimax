import VoteKernelNumerator

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

def tenthNum (v : ℝ) := 362880 + 3265920*v + 19595520*v^2 + 76204800*v^3 +
    200037600*v^4 + 360067680*v^5 + 440082720*v^6 + 350269920*v^7 +
    164189025*v^8 + 34459425*v^9

set_option maxHeartbeats 3500000 in
theorem period_ten {v : ℝ} (hv : 0 ≤ v) :
    362880*(1+2*v)^9*periodK 10 v = tenthNum v*periodK 1 v := by
  have h := kernel_num hv 9
  have he : numK 9 v = tenthNum v := by
    norm_num [numK,tenthNum]
    ring
  rw [he] at h
  norm_num [Nat.factorial] at h
  exact h

set_option maxHeartbeats 2200000 in
theorem tenth_scalar {v : ℝ} (hv : 3/2 ≤ v) :
    √(10*v)*tenthNum v ≤ (42/100)*(362880*(1+2*v)^9 * √(1+2*v)) := by
  have h₀ : 0 ≤ v := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity : 0 ≤ 10*v),mul_pow (42/100:ℝ),mul_pow,
    sq_sqrt (by positivity : 0 ≤ 1+2*v)]
  apply sub_nonneg.mp
  obtain ⟨w,hw,rfl⟩ := exists_nonneg_add_of_le hv
  unfold tenthNum
  ring_nf
  positivity

theorem tenth_period_bound {v : ℝ} (hv : 3/2 ≤ v) :
    √(10*v)*periodK 10 v ≤ (42/100)*(2*π) := by
  have h₀ : 0 ≤ v := by linarith
  have hp : 0 ≤ periodK 1 v := nonneg_of_mul_nonneg_right
    ((period_one h₀).symm ▸ (by positivity : (0:ℝ) ≤ 2*π)) (by positivity)
  have hh := mul_le_mul_of_nonneg_right (tenth_scalar hv) hp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 362880*(1+2*v)^9)
  linarith only [hh,congrArg (fun t : ℝ => √(10*v)*t) (period_ten h₀),
    congrArg (fun t : ℝ => (1+2*v)^9*t) (period_one h₀)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.period_ten
#print axioms Votes.Phase.Sparse.tenth_period_bound

