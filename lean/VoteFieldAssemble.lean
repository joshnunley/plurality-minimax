import VoteFieldOrdered

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

open Votes.Caps


theorem score_function (e : A) (f : Sample A n → ℝ) (g : ℕ → ℝ) :
    ∑ h ∈ range (n+1), g h * scoreSlice e f h =
    unifMean (fun x => g (count x e) * f x) := by
  unfold scoreSlice unifMean
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hx : count x e ∈ range (n+1) := mem_range.mpr
    (Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (by simp)))
  rw [sum_eq_single (count x e)]
  · simp only [pin,if_true,one_mul,mul_left_comm (g (count x e))]
  · intro j _ hj
    simp [pin,hj.symm]
  exact fun hn => (hn hx).elim

theorem score_total (e : A) (f : Sample A n → ℝ) :
    ∑ h ∈ range (n+1), scoreSlice e f h = unifMean f := by
  simpa only [one_mul] using score_function e f (fun _ => 1)

theorem win_height_function (e : A) (n : ℕ) (g : ℕ → ℝ) :
    size A * (∑ h ∈ range (n+1), g h * heightWin e n h) =
      unifMean (fun x : Sample A n => g (peak x)) := by
  unfold heightWin
  rw [score_function]
  apply mul_left_cancel₀ (pow_ne_zero n (size_pos A).ne')
  rw [mul_left_comm,←uniform_total,←uniform_total]
  exact win_function e n g

theorem win_total (e : A) (n : ℕ) :
    size A * (∑ h ∈ range (n+1), heightWin e n h) = 1 := by
  have h := win_height_function e n (fun _ => 1)
  simp only [one_mul] at h
  exact h.trans (const_avg (uniform A) n 1)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.score_function
#print axioms Votes.Phase.Sparse.win_height_function
#print axioms Votes.Phase.Sparse.win_total

