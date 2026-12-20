import VoteBenchmarkResponse

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

def misses (R : Rule A n) (x : Sample A n) : ℝ :=
  ∑ i, (R x).val i * (if count x i < peak x then 1 else 0)

omit [Nontrivial A] in
theorem missed_gap (R : Rule A n) (x : Sample A n) :
    (peak x:ℝ) - selected R x ≤ n * misses R x := by
  rw [peak_gap,misses,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ((R x).nn i)
  rcases (count_le x i).eq_or_lt with h|h
  · simp [h]
  rw [if_pos h,mul_one]
  have hu : peak x ≤ n := Finset.sup_le_iff.mpr fun j _ =>
    (card_filter_le _ _).trans_eq (by simp)
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hu)

omit [Nontrivial A] in
theorem mean_deficit [Nonempty A] {R : Rule A n} (hd : 0 < d)
    (hb : Bounds R d (bench A d)) :
    unifMean (fun x => (peak x:ℝ) - selected R x) =
      slope A n - (1-u A)/d := by
  have ht : (1-u A)/d = advantage R := (div_eq_iff hd.ne').mpr
    ((necessary hb).symm.trans (mul_comm _ _))
  rw [ht,advantage,slope,sub_sub_sub_cancel_right]
  simp only [unifMean,mul_sub,sum_sub_distrib]

theorem probability_lower {R : Rule A n} (hn : 0 < n) (hd : 0 < d)
    (hb : Bounds R d (bench A d)) :
    (1-u A)*(1/(cutoff A n)-1/d)/n ≤ unifMean (misses R) := by
  have ht := avg_le (uniform A) (missed_gap R)
  rw [mul_avg] at ht
  have he : (1-u A)*(1/(cutoff A n)-1/d) = slope A n - (1-u A)/d := by
    rw [cutoff,one_div,inv_div,mul_sub,mul_div_cancel₀ _ (sub_pos.mpr (u_lt_one A)).ne',
      ←mul_div_assoc,mul_one]
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn),he,←mean_deficit hd hb,mul_comm (unifMean _)]
  exact ht

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.mean_deficit
#print axioms Votes.Phase.Sparse.probability_lower

