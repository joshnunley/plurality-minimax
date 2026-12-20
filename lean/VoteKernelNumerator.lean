import VoteBinaryScale

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

def numK : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, v => 1+v
  | j+2, v => (2*((j:ℝ)+1)+1)*(1+v)*numK (j+1) v -
      ((j:ℝ)+1)^2*(1+2*v)*numK j v

theorem kernel_num {v : ℝ} (hv : 0 ≤ v) (j : ℕ) :
    (j.factorial:ℝ)*(1+2*v)^j*periodK (j+1) v = numK j v*periodK 1 v := by
  induction j using Nat.twoStepInduction with
  | zero => simp [numK]
  | one =>
    have h := kernel_recurrence hv 0
    norm_num [Nat.factorial,numK] at h ⊢
    linarith only [h]
  | more i ih it =>
    have h := kernel_recurrence hv (i+1)
    simp only [Nat.cast_succ] at h
    rw [numK,sub_mul,mul_assoc _ (numK (i+1) v),mul_assoc _ (numK i v),
      ←ih,←it,Nat.factorial_succ (i+1)]
    have he : periodK (i+1+2) v = periodK (i+2+1) v := rfl
    rw [he] at h
    have hh := congrArg (fun z : ℝ => (↑(i+1).factorial:ℝ)*(1+2*v)^(i+1)*z) h
    simp only [Nat.factorial_succ, Nat.cast_mul,Nat.cast_succ,pow_succ] at hh ⊢
    linarith only [hh]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.kernel_num

