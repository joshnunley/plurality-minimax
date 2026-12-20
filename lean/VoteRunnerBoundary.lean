import VoteRunnerBinomial

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem upper_complement (f : ℕ → ℝ) {h : ℕ} (hh : h ≤ n) :
    (∑ i ∈ range (h+1), f i) + above n h f = whole n f := by
  have he : (range (n+1)).filter (fun i => ¬ (h < i)) = range (h+1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [←he,add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

omit [Nontrivial A] in
theorem votes_above (e : A) {h : ℕ} (hh : h ≤ n) :
    size A * above n h (regularVotes e n) =
      (size A - 1)*n*above n h (sliceMass e n) - regularVotes e n h := by
  have hp : size A * (∑ t ∈ range (h+1), regularVotes e n t) -
      (size A - 1)*n*(∑ t ∈ range (h+1), sliceMass e n t) = regularVotes e n h := by
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    simp_rw [binom_flow]
    rw [sum_range_sub,outgoing,adjacent_mass]
    simp [outgoing]
  have ht := votes_total e n
  rw [←upper_complement _ hh,←upper_complement (sliceMass e n) hh] at ht
  linarith only [hp,ht]

omit [Nontrivial A] in
theorem tail_flow (e : A) {h : ℕ} (hh : h ≤ n) :
    size A * (whole n (regularVotes e n) * above n h (sliceMass e n) -
      whole n (sliceMass e n) * above n h (regularVotes e n)) =
    whole n (sliceMass e n) * regularVotes e n h := by
  rw [mul_sub,←mul_assoc,votes_total,mul_left_comm (size A),
    votes_above e hh]
  ring

def Crossing (e : A) (n h : ℕ) :=
  let T := whole n (sliceMass e n)
  let U := whole n (rivalMass e n)
  let t := above n h (sliceMass e n)
  let u := above n h (rivalMass e n)
  (size A - 2)*U*T*regularVotes e n h ≤
    size A * (n * cutoff A n) * whole n (rivalExcess e n) * (T*u - U*t)

theorem bound_from_crossing {h : ℕ} (hh : h ≤ n) (hc : Crossing e n h) : RunnerBound e n h := by
  unfold RunnerBound
  dsimp only
  apply le_of_mul_le_mul_left _ (size_pos A)
  rw [mul_left_comm (size A),tail_flow e hh]
  unfold Crossing at hc
  dsimp only at hc
  linarith only [hc]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.votes_above
#print axioms Votes.Phase.Sparse.tail_flow
#print axioms Votes.Phase.Sparse.bound_from_crossing

