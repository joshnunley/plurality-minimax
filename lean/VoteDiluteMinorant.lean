import VoteDiluteWeight

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


/-- A polynomial minorant whose integral over the unit interval is one. -/
def diluteCurve (z : ℝ) := 8/5 * (1+(1-z)/4) * (1-z) * (3/4+z)

def dilutePrimitive (z : ℝ) :=
  1 - 8/5 * (7/8 * (1-z)^2 - 3/16 * (1-z)^3 - 1/16 * (1-z)^4)

theorem curve_deriv (z : ℝ) : HasDerivAt dilutePrimitive (diluteCurve z) z := by
  have h := (hasDerivAt_id' z).const_sub 1
  convert! (((((h.pow 2).const_mul (7/8)).sub
    ((h.pow 3).const_mul (3/16))).sub ((h.pow 4).const_mul (1/16))).const_mul
    (8/5)).const_sub 1 using 1
  simp only [diluteCurve]
  norm_num
  ring

theorem curve_bounds {z : ℝ} (hz : 0 ≤ z) (ht : z ≤ 1) :
    0 ≤ diluteCurve z ∧ diluteCurve z ≤ 7/2 * (1-z) := by
  have hv := sub_nonneg.mpr ht
  unfold diluteCurve
  refine ⟨by positivity,?_⟩
  have h : (1+(1-z)/4)*(3/4+z) ≤ (5/4)*(7/4) := by
    gcongr <;> linarith only [hz,ht]
  linarith only [mul_le_mul_of_nonneg_right h hv]

theorem curve_lower {z w a : ℝ} (ht : z ≤ 1)
    (hw : 0 ≤ w) (hu : w ≤ 1/4)
    (hb : 1 - w*(1-z) - z^2 ≤ a) :
    7/12 * diluteCurve z ≤ 14/15 * (1 + w*(1-z)) * a := by
  have hv := sub_nonneg.mpr ht
  have he := mul_nonneg (sub_nonneg.mpr hu) hv
  have hm := mul_nonneg he (show 0 ≤ (1/4+w)*(1-z) + z^2 by positivity)
  have hn := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+w*(1-z) by positivity)
  unfold diluteCurve
  linarith only [hm,hn]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.curve_deriv
#print axioms Votes.Phase.Sparse.curve_bounds
#print axioms Votes.Phase.Sparse.curve_lower

