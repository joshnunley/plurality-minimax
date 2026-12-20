import VoteDiluteCurve

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


theorem dilution_gain (e : A) [Nontrivial (others e)]
    (hn : 9 ≤ n) (hm : 40 ≤ Fintype.card A) (hu : (n:ℝ)*u A ≤ 1/4) :
    ↑(n+1) ≤ (size A - 1)^2 *
      (maxMean (uniform (others e)) (n+1) - maxMean (uniform A) (n+1)) := by
  let F := fun z => diluteGain e n z - ↑(n+1)*dilutePrimitive z
  let G := fun z => ↑(n+1) * (diluteWeight A n z *
        unifMean (fun x : Sample A n => diluteAdv z x)) - ↑(n+1)*diluteCurve z
  have he (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) : HasDerivAt F (G z) z :=
    (dilute_gain_deriv e n hz.1).sub ((curve_deriv z).const_mul _)
  have hf : MonotoneOn F (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z hz => (he z hz).continuousAt.continuousWithinAt)
      (fun z hz => (he z (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have ht := (interior_subset hz : z ∈ Set.Icc (0:ℝ) 1)
    rw [(he z ht).deriv]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (dilute_curve A hn hm hu ht.1 ht.2)
      (Nat.cast_nonneg (α:=ℝ) (n+1)))
  have h := hf (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h₀ : dilutePrimitive 0 = 0 := by norm_num [dilutePrimitive]
  have h₁ : dilutePrimitive 1 = 1 := by norm_num [dilutePrimitive]
  simp only [F,h₀,h₁,mul_zero,mul_one,sub_zero] at h
  rw [←dilute_gain_change]
  linarith only [h]

theorem peak_denominator_pos (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (hn : 0 < n) :
    0 < size A * maxMean (uniform A) n - n := by
  have h := mul_pos (size_pos A) (slope_pos (A:=A) hn)
  change 0 < size A * (maxMean (uniform A) n - n*u A) at h
  rwa [mul_sub,mul_left_comm (size A) (n:ℝ),size_u,mul_one] at h

theorem adjacent_iff_gain (e : A) [Nontrivial (others e)] (hn : 0 < n) :
    cutoff (others e) n ≤ cutoff A n ↔
    (n:ℝ) - maxMean (uniform A) n ≤ (size A - 1)^2 *
      (maxMean (uniform (others e)) n - maxMean (uniform A) n) := by
  rw [cutoff_formula hn,cutoff_formula hn]
  change (size (others e) - 1)/(size (others e) * maxMean (uniform (others e)) n - n)
    ≤ (size A - 1)/(size A * maxMean (uniform A) n - n) ↔ _
  rw [div_le_div_iff₀ (peak_denominator_pos _ hn) (peak_denominator_pos _ hn),size_others]
  constructor <;> intro h <;> linarith only [h]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.dilution_gain
#print axioms Votes.Phase.Sparse.adjacent_iff_gain

