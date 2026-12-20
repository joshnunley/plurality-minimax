import VoteFieldUnique

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


theorem gap_word (x : Sample A n) :
    (∑ i, (count x i:ℝ) * ((peak x:ℝ) - oppMax i (count x))) = (peak x:ℝ) * topGap x := by
  rw [topGap,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases (opp_le i x).eq_or_lt with h|h
  · rw [h,sub_self,mul_zero,mul_zero]
  have hc := (mem_filter.mp (show i ∈ winners x by rw [gap_leader x i h];simp)).2
  rw [hc]

omit [Nontrivial A] in
theorem gap_word_add (x : Sample A n) :
    (∑ i, ((peak (addVote i x):ℝ) - oppMax i (count (addVote i x)))) =
    topGap x + (winners x).card := by
  simp only [peak_add_exact,opp_add_same,Nat.cast_add,apply_ite Nat.cast,
    Nat.cast_zero,Nat.cast_one,add_sub_assoc,sum_add_distrib,sum_boole]
  exact add_comm _ _

theorem gap_mark (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :
    unifMean (fun x : Sample A (n+1) => (peak x:ℝ) * topGap x) =
      ↑(n+1) * u A * gapMean A n + unifMean (fun x : Sample A (n+1) => loneScore x) := by
  have h := leader_mark n (fun (i : A) c => (↑(univ.sup c : ℕ):ℝ) - oppMax i c)
  have hp {l : ℕ} (x : Sample A l) : univ.sup (count x) = peak x := rfl
  simp only [hp,gap_word,gap_word_add] at h
  rw [h,lone_identity,extraLeaders,add_sub_cancel,←mul_add,gapMean]
  simp only [unifMean,mul_add,sum_add_distrib]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.gap_word
#print axioms Votes.Phase.Sparse.gap_word_add
#print axioms Votes.Phase.Sparse.gap_mark

