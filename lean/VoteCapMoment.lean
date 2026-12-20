import VoteCapMaximum

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem cap_quadratic (hx : 0 ≤ x) (hu : x ≤ 1) (m : ℕ) :
    (1-x)^m ≤ 1 - m*x + (m:ℝ)*(m-1)/2*x^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    have hv : 0 ≤ (m:ℝ)*(m-1)*x^3 := by
      cases m with
      | zero => simp
      | succ m => rw [Nat.cast_succ,add_sub_cancel_right];positivity
    linarith only [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu),hv]

theorem quadratic_maximum (e : A) (n h : ℕ) :
    size A * countTail e n h - size A * (size A-1)/2 * (countTail e n h)^2 ≤
      maximumTail A n h := by
  obtain ⟨hl,hu⟩ := count_tail_unit e n h
  unfold size
  linarith only [maximum_tail e n h,cap_quadratic hl hu (Fintype.card A)]

theorem capped_moment (e : A) (n h : ℕ) :
    (n - maxMean (uniform A) n) - n*(1-countTail e n h)^Fintype.card A ≤
      unifMean (fun x : Sample A n => if h < peak x then ((n:ℝ)-peak x) else 0) := by
  have hc := maximum_tail e n h
  have hh : unifMean (fun x : Sample A n => (n:ℝ) *
      (if h < peak x then 1 else 0) - peak x) ≤
      unifMean (fun x : Sample A n => if h < peak x then ((n:ℝ)-peak x) else 0) := by
    apply avg_le
    intro x
    split <;> simp
  simp only [unifMean,mul_sub,sum_sub_distrib,mul_left_comm (mass _ _) (n:ℝ),
    ←mul_sum] at hh
  unfold maximumTail unifMean at hc
  unfold maxMean mean unifMean
  linarith only [hh,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) n)]

theorem peak_tail_lower (e : A) [Nontrivial (others e)] (hn : 2 ≤ n) (h : ℕ) :
    1 - (n:ℝ)*(1-countTail e n h)^Fintype.card A/(n - maxMean (uniform A) n) ≤
    peakTail A n h := by
  have hx := coincident_count e hn
  rw [peakTail]
  conv_lhs => lhs; rw [←div_self hx.ne']
  rw [←sub_div]
  exact div_le_div_of_nonneg_right (capped_moment e n h) hx.le

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.quadratic_maximum
#print axioms Votes.Phase.Sparse.peak_tail_lower

