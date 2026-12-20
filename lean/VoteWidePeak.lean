import VoteSparse

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

omit [Nontrivial A] in
theorem peak_precise (p : Dist A) (hn : 0 < n) :
    Force.maxMean p n ≤ 1+(n:ℝ)*((n:ℝ)-1)/2 * squares p := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n; simpa using peak_one p
    have h : 0 < n := by omega
    apply (peak_step p h).trans
    rw [Nat.cast_succ]
    linarith only [ih h]

omit [Nontrivial A] in
theorem peak_two (ha : Leads p a) (hne : b ≠ a) (n : ℕ) :
    avg p (fun x : Sample A n => (peak (addVote a (addVote b x)):ℝ)) ≤
      1+((n:ℝ)+2)^2/2*p.val a := by
  have hp := p.nn a
  by_cases h : n = 0
  · subst n
    apply le_trans (b:=1) _ (le_add_of_nonneg_right (by positivity))
    rw [←const_avg p 0 1]
    apply avg_le
    intro x
    have hc (v : A) : count x v = 0 := by simp [count]
    have he : peak (addVote a (addVote b x)) ≤ 1 := by
      apply Finset.sup_le_iff.mpr
      intro j _
      rw [count_add,count_add,hc]
      split_ifs <;> first | omega | exact (hne (by subst_vars;rfl)).elim
    exact_mod_cast he
  have hn : 0 < n := by omega
  have hh (x : Sample A n) :
      (peak (addVote a (addVote b x)):ℝ) ≤ (peak x:ℝ) + count x b + count x a := by
    have hv := peak_head (Nat.succ_pos _) (addVote b x) a
    rw [count_add,if_neg hne,zero_add] at hv
    exact_mod_cast hv.trans (Nat.add_le_add_right (peak_head hn x b) _)
  apply (avg_le p hh).trans
  rw [add_avg,add_avg]
  change Force.maxMean p n + Force.mean p (fun x : Sample A n => (count x b:ℝ)) +
    Force.mean p (fun x : Sample A n => (count x a:ℝ)) ≤ _
  rw [Force.mean_count,Force.mean_count]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hb := mul_le_mul_of_nonneg_left (squares_le ha)
    (show 0 ≤ (n:ℝ)*((n:ℝ)-1)/2 by have := sub_nonneg.mpr hn';positivity)
  linarith only [peak_precise p hn,hb,mul_le_mul_of_nonneg_left (ha b)
    (Nat.cast_nonneg (α:=ℝ) n),hp,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hp]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.peak_two

