import VoteSparseEnvelope

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem own_point (x : Sample A n) (hn : 0 < n) (hne : j ≠ k) :
    2 - (peak x:ℝ) ≤ ((n:ℝ)+1) *
      ((plurality (addVote j x)).val j - (plurality (addVote k x)).val j) := by
  by_cases h : peak x = 1
  · exact (show 2 - (peak x:ℝ) = 1 by norm_num [h]).trans_le (gain_distinct h hne)
  have hp := positive_peak hn x
  have hl : (2:ℝ) ≤ peak x := by exact_mod_cast (show 2 ≤ peak x by omega)
  exact (sub_nonpos.mpr hl).trans
    (mul_nonneg (by positivity) (sub_nonneg.mpr (own_vote x k j)))

theorem own_change (ha : Leads p a) (hn : 0 < n) (hne : j ≠ k) :
    1 - (n:ℝ)^2 * p.val a ≤ change (P A (n+1)) p (move j k) j := by
  have ht := avg_le p (fun x : Sample A n => own_point x hn hne)
  rw [mul_avg] at ht
  have he : avg p (fun x : Sample A n => 2 - (peak x:ℝ)) = 2 - Force.maxMean p n := by
    simp only [avg,mul_sub,sum_sub_distrib,←sum_mul,sum_mass _ p.total,one_mul,
      Force.maxMean,Force.mean]
  rw [he] at ht
  rw [P,derivative_move]
  apply le_trans (b:=2-Force.maxMean p n) (by linarith only [peak_lead ha hn])
  apply ht.trans_eq
  simp only [avg,added,mul_sub,sum_sub_distrib]

def worth (p : Dist A) (j k : A) (i : A) := if i=j then p.val k else p.val i

def reward (p : Dist A) (a j k : A) (d : ℝ) (x : Sample A n) :=
  (∑ i, worth p j k i * (plurality x).val i) + d * (plurality x).val a

theorem reward_limit (ha : Leads p a) (hd : 0 ≤ d) (hu : d ≤ 1)
    (hn : 0 < n) (x : Sample A n) (j k : A) :
    0 ≤ (n:ℝ) * reward p a j k d x ∧
      (n:ℝ) * reward p a j k d x ≤ envelope n (p.val a) (count x a) := by
  have hl (i : A) : 0 ≤ worth p j k i ∧ worth p j k i ≤ p.val a := by
    unfold worth
    split <;> exact ⟨p.nn _,ha _⟩
  have hp := Dist.nn (plurality x)
  rw [reward]
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      (sum_nonneg fun i _ => mul_nonneg (hl i).1 (hp i)) (mul_nonneg hd (hp _)))
  have hw : ∑ i, worth p j k i * (plurality x).val i ≤ p.val a := by
    apply (sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_right (hl i).2 (hp i)).trans_eq
    rw [←mul_sum,Dist.total,mul_one]
  rw [mul_add,envelope]
  exact add_le_add (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
    ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hp a) hu) (Nat.cast_nonneg _)).trans
      (ticket hn _ _))

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.own_change
#print axioms Votes.Phase.Sparse.reward_limit

