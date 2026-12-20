import VoteFieldRows

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

open Votes.Caps


theorem height_order (e : A) (n d : ℕ) {k l : ℕ} (h : k ≤ l) :
    heightClear e n d k * heightWin e n l ≤ heightClear e n d l * heightWin e n k := by
  by_cases hk : d < k
  · rw [height_clear,height_clear,if_pos hk,if_pos (hk.trans_le h),height_winner,height_winner]
    have he : heightWays e n k (k-(d+1)) 1 * Caps.avg (heightWays e n l l) ≤
        heightWays e n l (l-(d+1)) 1 * Caps.avg (heightWays e n k k) :=
      caps_average (uniform A).val (uniform A).nn _ hk h
    have hf (j : ℕ) : 0 ≤ heightFactor e n j :=
      mul_nonneg (Nat.cast_nonneg _) (atom_nn ((uniform A).nn e) _)
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (hf k) (hf l))]
  rw [height_clear,if_neg hk,zero_mul]
  apply mul_nonneg
  · exact sum_nonneg fun x _ => mul_nonneg (mass_nn _ _)
      (mul_nonneg (by simp only [pin];split <;> norm_num)
        (by simp only [marginEvent];split <;> norm_num))
  exact sum_nonneg fun x _ => mul_nonneg (mass_nn _ _)
    (mul_nonneg (by simp only [pin];split <;> norm_num) (Dist.nn _ _))

theorem ordered_mean (S : Finset ℕ) (f g : ℕ → ℝ)
    (h : ∀ i j, i ≤ j → f i * g j ≤ f j * g i) :
    (∑ i ∈ S, f i) * (∑ j ∈ S, (j:ℝ) * g j) ≤
    (∑ i ∈ S, (i:ℝ) * f i) * (∑ j ∈ S, g j) := by
  have hp (i j : ℕ) :
      f i * (j * g j) + f j * (i * g i) ≤ (i * f i) * g j + (j * f j) * g i := by
    rcases le_total i j with hij | hij
    · linarith only [mul_le_mul_of_nonneg_left (h i j hij)
        (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr hij))]
    linarith only [mul_le_mul_of_nonneg_left (h j i hij)
      (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr hij))]
  have hs := sum_le_sum (s:=S) fun i _ => sum_le_sum (s:=S) fun j _ => hp i j
  simp only [sum_add_distrib,←sum_mul,←mul_sum] at hs
  linarith only [hs]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.height_order
#print axioms Votes.Phase.Sparse.ordered_mean

