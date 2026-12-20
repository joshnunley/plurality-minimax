import VoteRunnerCompare

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [Nontrivial A] in
theorem adjacent_mass (e : A) (n s : ℕ) :
    size (others e)*(↑(s+1):ℝ)*sliceMass e n (s+1) = regularVotes e n s := by
  by_cases h : s < n
  · have hc : (s+1) * n.choose (s+1) = n.choose s * (n-s) := by
      cases n with
      | zero => omega
      | succ n =>
        rw [mul_comm,←Nat.add_one_mul_choose_eq,Nat.mul_comm, Nat.choose_mul_succ_eq]
    have hp : size (others e) ^ (n-s) = size (others e) ^ (n-(s+1)) * size (others e) := by
      rw [←pow_succ,show n-(s+1)+1 = n-s by omega]
    unfold regularVotes sliceMass
    rw [hp]
    have hh := congrArg (Nat.cast (R:=ℝ)) hc
    simp only [Nat.cast_mul] at hh
    linarith only [congrArg (fun x : ℝ => size (others e)^(n-(s+1))*size (others e)*x) hh]
  rw [regularVotes,show n-s=0 by omega,Nat.cast_zero,mul_zero,sliceMass,
    Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul,mul_zero]

def outgoing (e : A) (n s : ℕ) := size (others e) * s * sliceMass e n s

omit [Nontrivial A] in
theorem binom_flow (e : A) (n s : ℕ) :
    size A * regularVotes e n s - (size A - 1) * n * sliceMass e n s =
      outgoing e n (s+1) - outgoing e n s := by
  unfold outgoing
  rw [adjacent_mass,regularVotes,size_others]
  by_cases h : s ≤ n
  · rw [Nat.cast_sub h]
    ring
  rw [sliceMass,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
  simp

omit [Nontrivial A] in
theorem votes_total (e : A) (n : ℕ) :
    size A * whole n (regularVotes e n) = (size A - 1)*n*whole n (sliceMass e n) := by
  rw [whole,whole,mul_sum,mul_sum,←sub_eq_zero,←sum_sub_distrib]
  simp_rw [binom_flow]
  rw [sum_range_sub,outgoing,adjacent_mass,regularVotes, Nat.sub_self,Nat.cast_zero,mul_zero]
  simp [outgoing]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.adjacent_mass
#print axioms Votes.Phase.Sparse.binom_flow
#print axioms Votes.Phase.Sparse.votes_total

