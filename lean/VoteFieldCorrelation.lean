import VoteFieldAssemble

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


def PeakPositive (f : Sample A n → ℝ) : Prop :=
  maxMean (uniform A) n * unifMean f ≤ unifMean (fun x => (peak x:ℝ) * f x)

theorem peak_positive_sum {B : Type} (S : Finset B) (f : B → Sample A n → ℝ)
    (h : ∀ i ∈ S, PeakPositive (f i)) :
    PeakPositive (fun x => ∑ i ∈ S, f i x) := by
  have hh := sum_le_sum (s:=S) fun i hi => show
    maxMean (uniform A) n * unifMean (f i) ≤
    unifMean (fun x => (peak x:ℝ) * f i x) from h i hi
  rw [←mul_sum] at hh
  unfold unifMean at hh
  conv_lhs at hh => rhs;rw [sum_comm]
  conv_rhs at hh => rw [sum_comm]
  unfold PeakPositive unifMean
  simp_rw [mul_sum]
  simpa only [mul_sum] using hh

omit [Nontrivial A] in
theorem gap_involves (x : Sample A n) (e : A) :
    peak x ≤ max (count x e) (oppMax e (count x)) := by
  refine Finset.sup_le fun j _ => ?_
  by_cases h : j=e
  · subst j;exact le_max_left _ _
  exact le_trans (le_sup (mem_erase.mpr ⟨h,mem_univ _⟩)) (le_max_right _ _)

theorem margin_correlation (e : A) (n d : ℕ) :
    PeakPositive (fun x : Sample A n => marginEvent e d x) := by
  have h := ordered_mean (range (n+1)) (heightClear e n d) (heightWin e n)
    (fun _ _ => height_order e n d)
  have hh := mul_le_mul_of_nonneg_left h (size_pos A).le
  have hw := win_height_function e n (fun h => (h:ℝ))
  rw [mul_left_comm,mul_left_comm (size A) (∑ i ∈ range (n+1), (i:ℝ) * heightClear e n d i),
    hw,win_total,mul_one,mul_comm] at hh
  unfold heightClear at hh
  rw [score_total,score_function e _ (fun h => (h:ℝ))] at hh
  refine le_trans hh (le_of_eq ?_)
  apply congrArg unifMean
  funext x
  dsimp only [marginEvent]
  split
  · next hx =>
    have he : count x e = peak x := le_antisymm (count_le x e) (by
      have := gap_involves x e
      omega)
    rw [he]
  simp

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.peak_positive_sum
#print axioms Votes.Phase.Sparse.margin_correlation

