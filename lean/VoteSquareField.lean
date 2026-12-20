import VoteDistinctTaylor
import VoteFiveSevenths

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

omit [Nontrivial A] in
theorem peak_plus (x : Sample A n) :
    (peak x:ℝ) + clean x ≤ 2 + excess x := by
  rw [clean,excess]
  split
  next h =>
    have hh : (peak x:ℝ) ≤ 1 := by exact_mod_cast h
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) (peak x-2)]
  next h =>
    rw [Nat.cast_sub (by omega : 2 ≤ peak x)]
    push_cast; linarith

omit [Nontrivial A] in
theorem expected_peak [Nonempty A] (hn : (n:ℝ)*u A ≤ 1) (hu : (n:ℝ)^2*u A ≤ 1) :
    Force.maxMean (uniform A) n ≤ 1+19/48+(n:ℝ)*u A/3 := by
  have h := avg_le (uniform A) (fun x : Sample A n => peak_plus x)
  rw [add_avg,add_avg,const_avg] at h
  have hl : pairs n (u A) ≤ 1/2 := by
    unfold pairs
    linarith only [hu,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (u_pos A).le]
  change avg (uniform A) (fun x : Sample A n => (peak x:ℝ)) ≤ _
  linarith only [h,lowerExp_half hl,excess_mean (A:=A) n,clean_mean hn,
    mul_le_mul_of_nonneg_right hu (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (u_pos A).le)]

theorem square_odds (hn : 9 ≤ n) (hm : n^2 ≤ Fintype.card A) : 5/7 ≤ cutoff A n := by
  have h : (9:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n:ℝ)^2 ≤ size A := by unfold size;exact_mod_cast hm
  have hu := (mul_le_mul_of_nonneg_right h₁ (u_pos A).le).trans_eq (size_u A)
  have hs : (n:ℝ)*u A ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : (n:ℝ) ≤ (n:ℝ)^2) (u_pos A).le).trans hu
  rw [cutoff,le_div_iff₀ (slope_pos (by omega : 0 < n))]
  change 5/7 * (Force.maxMean (uniform A) n - n*u A) ≤ _
  linarith only [expected_peak hs hu, mul_le_mul_of_nonneg_right h (u_pos A).le, u_pos A]

/-- Both regimes, including the exact benchmark and the replacement
rule, for any number of candidates at least the square of the ballot count. -/
theorem square_field (hn : 9 ≤ n) (hm : n^2 ≤ Fintype.card A) : Conclusion A n := by
  exact five_sevenths (by omega) (square_odds (by omega) hm)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.expected_peak
#print axioms Votes.Phase.Sparse.square_odds
#print axioms Votes.Phase.Sparse.square_field

