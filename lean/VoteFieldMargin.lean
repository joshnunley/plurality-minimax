import VoteFieldCorrelation

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


omit [Nontrivial A] in
theorem margin_levels (x : Sample A n) (e : A) :
    ∑ d ∈ range n, marginEvent e d x = (peak x:ℝ) - oppMax e (count x) := by
  have hp : peak x ≤ n :=
    Finset.sup_le fun i _ => (card_filter_le _ _).trans_eq (by simp)
  have hi := gap_involves x e
  have hj := count_le x e
  have hk := opp_le e x
  have hs : (range n).filter (fun d => oppMax e (count x) + d < count x e) =
      range (peak x - oppMax e (count x)) := by
    ext d
    simp only [mem_range,mem_filter]
    omega
  unfold marginEvent
  rw [sum_boole,hs,card_range,Nat.cast_sub hk]

theorem height_gap_product (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :
    maxMean (uniform A) n * gapMean A n ≤ gapProduct A n := by
  have he : (fun x : Sample A n => topGap x) =
      fun x => ∑ e, ∑ d ∈ range n, marginEvent e d x := by
    funext x
    simp only [margin_levels,topGap]
  change PeakPositive (fun x : Sample A n => topGap x)
  rw [he]
  exact peak_positive_sum univ _ fun e _ =>
    peak_positive_sum (range n) _ fun d _ => margin_correlation e n d

theorem margin_strong (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (hn : 0 < n) :
    (slope A n + u A) * gapMean A n ≤ loneMean A n +
      2 * u A * (maxMean (uniform A) n - loneMean A n) :=
  margin_from_product hn (height_gap_product A n)

theorem margin_simple (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (hn : 0 < n) :
    (slope A n + u A) * gapMean A n ≤ maxMean (uniform A) n :=
  margin_from_product_simple hn (height_gap_product A n)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.margin_levels
#print axioms Votes.Phase.Sparse.height_gap_product
#print axioms Votes.Phase.Sparse.margin_strong
#print axioms Votes.Phase.Sparse.margin_simple

