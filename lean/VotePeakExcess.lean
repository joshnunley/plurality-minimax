import VoteNoMatch

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

def excess (x : Sample A n) : ℝ := ((peak x - 2 : ℕ) : ℝ)

omit [Nontrivial A] in
theorem excess_step (x : Sample A n) (j : A) :
    excess (addVote j x) ≤ excess x + (1/2)*((count x j:ℝ)*((count x j:ℝ)-1)) := by
  have hm : peak (addVote j x) ≤ max (peak x) (1+count x j) := by
    apply Finset.sup_le_iff.mpr
    intro i _
    rw [count_add]
    by_cases h : j = i
    · subst i
      rw [if_pos rfl]
      exact le_max_right _ _
    rw [if_neg h,zero_add]
    exact (count_le x i).trans (le_max_left _ _)
  have h₀ := count_le x j
  by_cases h : count x j ≤ 1
  · have he : peak (addVote j x)-2 ≤ peak x-2 := by omega
    rcases (show count x j = 0 ∨ count x j = 1 by omega) with hc|hc <;>
      simpa [excess,hc] using (Nat.cast_le (α:=ℝ)).mpr he
  have he : peak (addVote j x)-2 ≤ peak x-2+1 := by omega
  have hh := (Nat.cast_le (α:=ℝ)).mpr he
  rw [Nat.cast_add,Nat.cast_one] at hh
  have hc : (2:ℝ) ≤ count x j := by exact_mod_cast (show 2 ≤ count x j by omega)
  unfold excess
  nlinarith only [hh,hc]

omit [Nontrivial A] in
theorem excess_mean [Nonempty A] (n : ℕ) :
    avg (uniform A) (excess (n:=n)) ≤ (n:ℝ)^3*(u A)^2/6 := by
  induction n with
  | zero =>
    have h (x : Sample A 0) : excess x ≤ 0 := by
      have he : peak x ≤ 0 := Finset.sup_le_iff.mpr fun _ _ =>
        (card_filter_le _ _).trans_eq (by simp)
      simp [excess, Nat.eq_zero_of_le_zero he]
    simpa [const_avg] using avg_le (uniform A) h
  | succ n ih =>
    rw [avg_head]
    have ht (j : A) : avg (uniform A) (fun x : Sample A n => excess (addVote j x)) ≤
        (n:ℝ)^3*(u A)^2/6 + (1/2)*((n:ℝ)*(n-1:ℝ)*(u A)^2) := by
      apply (avg_le (uniform A) (fun x : Sample A n => excess_step x j)).trans
      rw [add_avg,mul_avg,count_pair]
      exact add_le_add ih le_rfl
    apply (sum_le_sum (s:=univ) fun j _ =>
      mul_le_mul_of_nonneg_left (ht j) ((uniform A).nn j)).trans
    rw [←sum_mul,Dist.total,one_mul,Nat.cast_succ]
    linarith only [sq_nonneg (u A),mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (u A))]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.excess_mean

