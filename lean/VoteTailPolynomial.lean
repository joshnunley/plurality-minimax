import VoteFarFirst

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def binWeight (k x : ℝ) (n j : ℕ) :=
  (n.choose j:ℝ) * (1+x)^j * (k-x)^(n-j)

def binSum (k : ℝ) (n : ℕ) (g : ℕ → ℝ) (x : ℝ) :=
  ∑ j ∈ range (n+1), binWeight k x n j * g j

theorem bin_step (k x : ℝ) (n j : ℕ) :
    binWeight k x (n+1) (j+1) =
      (1+x)*binWeight k x n j + (k-x)*binWeight k x n (j+1) := by
  rcases le_or_gt (j+1) n with hj|hj
  · rw [binWeight,binWeight,binWeight,Nat.choose_succ_succ,Nat.cast_add,
      Nat.add_sub_add_right,pow_succ (1+x) j,
      show n-j=n-(j+1)+1 by omega,pow_succ (k-x)]
    ring
  rw [binWeight,binWeight,binWeight,Nat.choose_succ_succ,Nat.choose_eq_zero_of_lt hj,
    Nat.add_zero,Nat.add_sub_add_right,Nat.cast_zero,pow_succ (1+x) j]
  ring

theorem sum_step (k x : ℝ) (n : ℕ) (g : ℕ → ℝ) :
    binSum k (n+1) g x =
      (1+x)*binSum k n (fun j => g (j+1)) x + (k-x)*binSum k n g x := by
  have h₀ : binWeight k x (n+1) 0 = (k-x)*binWeight k x n 0 := by
    simp [binWeight,pow_succ,mul_comm]
  have hu : binWeight k x n (n+1) = 0 := by simp [binWeight]
  have hd : (∑ j ∈ range (n+1), binWeight k x n (j+1)*g (j+1)) +
      binWeight k x n 0 * g 0 = binSum k n g x := by
    rw [←sum_range_succ' (fun i => binWeight k x n i * g i),sum_range_succ,hu,zero_mul,add_zero]
    rfl
  rw [binSum,sum_range_succ']
  simp_rw [bin_step,add_mul ((1+x)*_) ((k-x)*_),mul_assoc (1+x),mul_assoc (k-x)]
  rw [sum_add_distrib,←mul_sum,←mul_sum,h₀,add_assoc,←hd,binSum]
  ring

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.bin_step
#print axioms Votes.Phase.Sparse.sum_step

