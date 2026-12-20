import VoteOrientation

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

omit [DecidableEq A] [Nontrivial A] in
theorem avg_head (p : Dist A) (f : Sample A (n+1) → ℝ) :
    avg p f = ∑ j, p.val j * avg p (fun x : Sample A n => f (addVote j x)) := by
  rw [avg_cons]
  simp only [addVote,avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

omit [Nontrivial A] in
theorem peak_head (hn : 0 < n) (x : Sample A n) (j : A) :
    peak (addVote j x) ≤ peak x + count x j := by
  rw [peak]
  apply Finset.sup_le_iff.mpr
  intro i _
  rw [count_add]
  by_cases h : j = i
  · subst i
    rw [if_pos rfl]
    exact Nat.add_le_add_right (positive_peak hn x) _
  rw [if_neg h,zero_add]
  exact (count_le x i).trans (Nat.le_add_right _ _)

omit [Nontrivial A] in
theorem peak_step (p : Dist A) (hn : 0 < n) :
    Force.maxMean p (n+1) ≤ Force.maxMean p n + n * squares p := by
  change avg p (fun x : Sample A (n+1) => (peak x:ℝ)) ≤ _
  rw [avg_head]
  calc
    _ ≤ ∑ j, p.val j * (Force.maxMean p n + (n:ℝ) * p.val j) := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (p.nn j)
      rw [←Force.mean_count p j n]
      change _ ≤ avg p (fun x : Sample A n => (peak x:ℝ)) + avg p (fun x => (count x j:ℝ))
      rw [←add_avg]
      exact avg_le p fun x => by rw [←Nat.cast_add];exact Nat.cast_le.mpr (peak_head hn x j)
    _ = _ := by
      simp only [mul_add,mul_left_comm _ (n:ℝ),sum_add_distrib,←sum_mul,←mul_sum,p.total,one_mul,
        squares,sq]

omit [Nontrivial A] in
theorem peak_one (p : Dist A) : Force.maxMean p 1 ≤ 1 := by
  rw [←const_avg p 1 1]
  apply avg_le
  intro x
  have h : peak x ≤ 1 :=
    Finset.sup_le_iff.mpr fun _ _ => (card_filter_le _ _).trans_eq (by simp)
  exact_mod_cast h

omit [Nontrivial A] in
theorem peak_bound (p : Dist A) (hn : 0 < n) :
    Force.maxMean p n ≤ 1+(n:ℝ)^2 * squares p := by
  have hs : 0 ≤ squares p := sum_nonneg fun _ _ => sq_nonneg _
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n; exact (peak_one p).trans (le_add_of_nonneg_right (by positivity))
    have h : 0 < n := by omega
    apply (peak_step p h).trans
    rw [Nat.cast_succ]
    linarith only [ih h,hs,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hs]

omit [Nontrivial A] in
theorem peak_lead (ha : Leads p a) (hn : 0 < n) :
    Force.maxMean p n ≤ 1+(n:ℝ)^2 * p.val a :=
  (peak_bound p hn).trans (by gcongr;exact squares_le ha)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.peak_bound

