import VoteFieldSecond

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


theorem margin_equiv (hn : 0 < n) (r : ℝ) :
    MarginBound A n r ↔
      r * (size A - 1) * gapMean A n ≤ ((r-1) * size A + 2) * slope A n := by
  have h : size A * cutoff A n * slope A n = size A - 1 := by
    rw [cutoff,mul_assoc,div_mul_cancel₀ _ (slope_pos (A:=A) hn).ne',mul_sub,mul_one,size_u]
  rw [MarginBound,←mul_le_mul_iff_left₀ (slope_pos (A:=A) hn)]
  constructor <;> intro ht <;>
    linarith only [ht,congrArg (fun v : ℝ => r * v * gapMean A n) h]

theorem margin_from_ratio (hn : 0 < n) (hr : 0 ≤ r)
    (hg : r * gapMean A n ≤ (r-1) * slope A n) : MarginBound A n r := by
  rw [margin_equiv hn]
  linarith only [mul_le_mul_of_nonneg_left hg (size_pos A).le,
    mul_nonneg hr (gap_nn A n),slope_pos (A:=A) hn]

theorem margin_sparse (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hn : 20 ≤ n) (hm : 4*n ≤ Fintype.card A) :
    MarginBound A n (14/5) := by
  apply margin_from_ratio (by omega) (by norm_num)
  linarith only [margin_sparse_ratio A hn hm]

theorem margin_from_slope (hn : 0 < n) (hr : 0 ≤ r)
    (hh : r * (slope A n + n * u A) ≤ (r-1) * (slope A n + u A) * slope A n) :
    MarginBound A n r := by
  apply margin_from_ratio hn hr
  apply le_of_mul_le_mul_left _ (add_pos (slope_pos (A:=A) hn) (u_pos A))
  have he : slope A n = maxMean (uniform A) n - n*u A := rfl
  linarith only [hh,congrArg (fun z : ℝ => r*z) he,
    mul_le_mul_of_nonneg_left (margin_simple A hn) hr]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.margin_equiv
#print axioms Votes.Phase.Sparse.margin_sparse
#print axioms Votes.Phase.Sparse.margin_from_slope

