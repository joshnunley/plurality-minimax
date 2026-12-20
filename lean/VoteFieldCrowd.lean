import VoteFieldSparse

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


def crowd (x : Sample A n) : ℝ := (winners x).card

theorem crowd_score (x : Sample A n) :
    crowd x * (peak x:ℝ) ≤ n := by
  have hh := sum_le_sum_of_subset_of_nonneg
    (f:=fun i => (count x i:ℝ)) (subset_univ (winners x))
    (fun i _ _ => Nat.cast_nonneg _)
  rw [count_total,sum_congr (s₁:=winners x) rfl (fun i hi => congrArg (Nat.cast (R:=ℝ))
    (show count x i = peak x from (mem_filter.mp hi).2)),sum_const,nsmul_eq_mul] at hh
  exact hh

theorem crowd_le (hn : 0 < n) (x : Sample A n) : crowd x ≤ n := by
  have h : (1:ℝ) ≤ peak x := by exact_mod_cast positive_peak hn x
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) h).trans (crowd_score x)

theorem crowd_one (x : Sample A n) (hx : peak x = 1) : crowd x = n := by
  have hh (i : A) : (count x i:ℝ) = if count x i = peak x then 1 else 0 := by
    have hi := count_le x i
    split
    · next he => simp [he,hx]
    rw [show count x i = 0 by omega,Nat.cast_zero]
  have h := count_total x
  simp_rw [hh] at h
  rw [sum_boole] at h
  exact h

theorem lone_two (hn : 2 ≤ n) (x : Sample A n) :
    2 * loneFlag x ≤ loneScore x := by
  unfold loneFlag loneScore
  split
  · next h =>
    rw [mul_one]
    have hh : peak x ≠ 1 := by
      intro he
      have hx := crowd_one x he
      rw [crowd,h] at hx
      have : 1 = n := by exact_mod_cast hx
      omega
    have := positive_peak (by omega : 0 < n) x
    exact_mod_cast (show 2 ≤ peak x by omega)
  simp

theorem crowd_lower (x : Sample A n) (j : A) :
    (if count x j = peak x then 0 else crowd x) ≤ crowd (addVote j x) := by
  by_cases h : count x j = peak x
  · rw [if_pos h];exact Nat.cast_nonneg _
  rw [if_neg h,crowd,crowd,Nat.cast_le]
  refine card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,?_⟩
  have he := (mem_filter.mp hi).2
  rw [count_add,peak_add_exact,if_neg h,if_neg (show j ≠ i from fun e => h (e ▸ he)),he]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.crowd_le
#print axioms Votes.Phase.Sparse.crowd_one
#print axioms Votes.Phase.Sparse.lone_two
#print axioms Votes.Phase.Sparse.crowd_lower

