import VotePairMargin

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

/-- The paper and both C++ programs use c_m. The earlier Lean name
slope stands for the unnormalized excess u_m, not c_m. -/
def fieldSlope (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :=
  slope A n / (1-u A)

theorem field_scale (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :
    (size A-1)*fieldSlope A n = size A*slope A n := by
  have hs : (1-u A)*fieldSlope A n = slope A n :=
    mul_div_cancel₀ _ (sub_pos.mpr (u_lt_one A)).ne'
  rw [←hs,←mul_assoc,mul_sub,mul_one,size_u]

theorem field_pos (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hn : 0 < n) : 0 < fieldSlope A n :=
  div_pos (slope_pos hn) (sub_pos.mpr (u_lt_one A))

theorem inverse_field (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :
    cutoff A n = (fieldSlope A n)⁻¹ := by rw [fieldSlope,inv_div];rfl

/-- The grid is given in units per one, the error and separation in grid units. -/
def RoundedPair (prev curr scale err sep : ℝ) : Prop :=
  ∃ p q : ℕ, |scale*prev-p| ≤ err ∧ |scale*curr-q| ≤ err ∧ (q:ℝ)+sep ≤ p

theorem pair_order {prev curr scale err sep : ℝ} (hs : 0 < scale) (he : 2*err ≤ sep)
    (hc : RoundedPair prev curr scale err sep) : curr ≤ prev := by
  obtain ⟨p,q,hp,hq,h⟩ := hc
  apply le_of_mul_le_mul_left _ hs
  linarith only [(abs_le.mp hp).1,(abs_le.mp hq).2,he,h]

def PairChecks (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ (e : A) [Nontrivial (others e)],
    if Fintype.card A ≤ 32 then
      RoundedPair (fieldSlope (others e) n) (fieldSlope A n) (2^40) 2 4
    else
      RoundedPair (fieldSlope (others e) n) (fieldSlope A n)
        (2^55) (4*2^55/1000000) (2^55/100000)

theorem adjacent_pairs (hn : 0 < n) (hc : PairChecks A n) : Adjacent A n := by
  intro e _
  rw [inverse_field,inverse_field]
  apply inv_anti₀ (field_pos A hn)
  specialize hc e
  split at hc <;> exact pair_order (by norm_num) (by norm_num) hc

theorem field_margin (hn : 0 < n) {a : ℝ}
    (hc : (size A-2)*fieldSlope A n ≤
       a*size A*(fieldSlope A n-gapMean A n)) : MarginBound A n a := by
  rw [MarginBound,inverse_field]
  apply le_of_mul_le_mul_right _ (field_pos A hn)
  rw [mul_assoc,mul_assoc,sub_mul 1,one_mul,mul_right_comm (fieldSlope A n)⁻¹,
    inv_mul_cancel₀ (field_pos A hn).ne',one_mul,←mul_assoc a]
  exact hc

def expectedPrevious (e : A) [Nonempty (others e)] (n : ℕ) :=
  ∑ s ∈ range (n+1), countAtom e n s * fieldSlope (others e) (n-s)

theorem gap_scale_exact (e : A) [Nontrivial (others e)] (n : ℕ) :
    (size A-1)*gapMean A n =
      (size A-1)^2*fieldSlope A n - size A*(size A-2)*expectedPrevious e n := by
  have hs : (size A-2)*expectedPrevious e n =
      (size A-1)*(slope A n-u A*gapMean A n) := by
    rw [←field_slices e,expectedPrevious,mul_sum,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have h := field_scale (others e) (n-s)
    rw [size_others,sub_sub,show (1:ℝ)+1=2 by norm_num] at h
    rw [mul_left_comm,h,mul_left_comm]
  rw [mul_assoc (size A) (size A-2),hs,pow_two,mul_assoc (size A-1) (size A-1),
    field_scale,mul_left_comm (size A) (size A-1),mul_sub (size A) (slope A n),
    ←mul_assoc (size A) (u A),size_u]
  ring

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.field_scale
#print axioms Votes.Phase.Sparse.inverse_field
#print axioms Votes.Phase.Sparse.pair_order
#print axioms Votes.Phase.Sparse.adjacent_pairs
#print axioms Votes.Phase.Sparse.field_margin
#print axioms Votes.Phase.Sparse.gap_scale_exact
