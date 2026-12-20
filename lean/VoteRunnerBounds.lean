import VoteRunnerSums

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def whole (n : ℕ) (f : ℕ → ℝ) := ∑ s ∈ range (n+1), f s

def above (n h : ℕ) (f : ℕ → ℝ) := ∑ s ∈ range (n+1) with h < s, f s

omit [Nontrivial A] in
theorem sample_count_pos (e : A) [Nonempty (others e)] (n : ℕ) :
    0 < whole n (sliceMass e n) := by
  have h : 0 < sliceMass e n 0 := by
    unfold sliceMass
    rw [Nat.choose_zero_right,Nat.cast_one,one_mul]
    exact pow_pos (size_pos _) _
  exact h.trans_le (single_le_sum (f:=sliceMass e n) (fun _ _ => sliceMass_nn _ _ _)
    (mem_range.mpr (Nat.succ_pos n)))

omit [Nontrivial A] in
theorem rival_count_pos (e : A) [Nonempty (others e)] (hn : 2 ≤ n) :
    0 < whole n (rivalMass e n) := by
  have hu : 0 < extraMass e (n-1) 1 := by
    obtain ⟨i⟩ := (inferInstance : Nonempty (others e))
    let y : Sample (others e) 1 := fun _ => i
    have hy : peak y ≤ 1 := Finset.sup_le fun j _ =>
      (card_filter_le _ _).trans_eq (by simp)
    have he := (extra_pos e (n-1) y).mpr (by omega)
    exact he.trans_le (single_le_sum (f:=winExtra e (n-1)) (fun _ _ => extra_nonneg _ _ _)
      (mem_univ y))
  have hp : 0 < rivalMass e n (n-1) := by
    rw [rivalMass,show n-(n-1) = 1 by omega,Nat.cast_one,one_mul]
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) hu
  exact hp.trans_le (single_le_sum (f:=rivalMass e n)
    (fun s _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (extraMass_nn _ _ _)))
    (mem_range.mpr (by omega)))

theorem tail_algebra {N K T U B E V t u b z v : ℝ}
    (hN : 0 ≤ N) (hT : 0 < T) (hU : 0 < U)
    (he : N*(B-E) - K*V = 0) (hb : T*b ≤ B*t) (hz : E*u ≤ U*z)
    (hh : K*U*(V*t-T*v) ≤ N*E*(T*u-U*t)) : N*(b-z) - K*v ≤ 0 := by
  apply nonpos_of_mul_nonpos_right _ (mul_pos hT hU)
  linarith only [hh,mul_le_mul_of_nonneg_left hb (mul_nonneg hN hU.le),
    mul_le_mul_of_nonneg_left hz (mul_nonneg hN hT.le),
    congrArg (fun x : ℝ => U*t*x) he]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.sample_count_pos
#print axioms Votes.Phase.Sparse.rival_count_pos
#print axioms Votes.Phase.Sparse.tail_algebra

