import VoteCapProduct

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem count_tail_unit (e : A) (n h : ℕ) :
    0 ≤ countTail e n h ∧ countTail e n h ≤ 1 := by
  have hn : 0 ≤ countTail e n h := sum_nonneg fun _ _ => mul_nonneg
    (mass_nn _ _) (by dsimp only;split <;> norm_num)
  have hp : 0 ≤ 1-countTail e n h := by
    rw [←no_more]
    exact sum_nonneg fun _ _ => mul_nonneg (mass_nn _ _) (by dsimp only;split <;> norm_num)
  exact ⟨hn,sub_nonneg.mp hp⟩

theorem caps_le (e : A) (n h : ℕ) (W : Finset A) :
    capProb (uniform A) W n h ≤ (1-countTail e n h)^W.card := by
  induction W using Finset.induction_on with
  | empty =>
    simp [capProb,capValue,const_avg]
  | @insert j W hj ih =>
    apply le_trans (cap_step (uniform A) hj n h)
    rw [no_more,countTail_same j e,card_insert_of_notMem hj,pow_succ]
    exact mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (count_tail_unit _ _ _).2)

def maximumTail (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n h : ℕ) :=
  unifMean (fun x : Sample A n => if h < peak x then (1:ℝ) else 0)

theorem maximum_tail (e : A) (n h : ℕ) :
    1 - (1 - countTail e n h)^(Fintype.card A) ≤ maximumTail A n h := by
  have he : capProb (uniform A) univ n h + maximumTail A n h = 1 := by
    change avg (uniform A) _ +
      avg (uniform A) (fun x : Sample A n => if h < peak x then (1:ℝ) else 0) = 1
    rw [←add_avg]
    have hu (x : Sample A n) :
        capValue univ h (count x) + (if h < peak x then (1:ℝ) else 0) = 1 := by
      unfold capValue peak
      split <;> split <;> first | omega | norm_num
    simp only [hu,const_avg]
  have hh := caps_le e n h univ
  rw [card_univ] at hh
  linarith only [he,hh]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.count_tail_unit
#print axioms Votes.Phase.Sparse.caps_le
#print axioms Votes.Phase.Sparse.maximum_tail

