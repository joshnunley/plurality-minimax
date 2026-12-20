import VoteBridgeField

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

/-- Grid inputs of margin.hpp, expressed without rounding directions
hidden inside integer division. w is a lower bound, G an upper bound. -/
def AnchorCheck (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) (a : ℝ) :=
  ∃ (e : A) (_ : Nontrivial (others e)), ∃ (v w : ℕ) (G : ℤ),
    |2^40*fieldSlope A n-v| ≤ 2 ∧ (w:ℝ) ≤ 2^40*expectedPrevious e n ∧
    (size A-1)^2*((v:ℝ)+2) - size A*(size A-2)*w ≤ (size A-1)*G ∧
    (size A-2)*((v:ℝ)+2) ≤ a*size A*((v:ℝ)-2-G)

theorem margin_anchor (hn : 0 < n) (hm : 3 ≤ Fintype.card A) {a : ℝ}
    (ha : 0 ≤ a) (hc : AnchorCheck A n a) : MarginBound A n a := by
  obtain ⟨e,hi,v,w,G,hv,hw,hG,ht⟩ := hc
  have h₃ : 3 ≤ size A := by unfold size;exact_mod_cast hm
  have hh : 2^40*fieldSlope A n ≤ (v:ℝ)+2 := by linarith only [(abs_le.mp hv).2]
  have hg : 2^40*gapMean A n ≤ (G:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < size A-1 by linarith)
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (size A-1)),hG,
      mul_le_mul_of_nonneg_left hw (mul_nonneg (size_pos A).le (by linarith : 0 ≤ size A-2)),
      gap_scale_exact e n]
  have hl : (v:ℝ)-2-G ≤ 2^40*(fieldSlope A n-gapMean A n) := by
    linarith only [hg,(abs_le.mp hv).1]
  apply field_margin hn
  linarith only [ht,mul_le_mul_of_nonneg_left hl (mul_nonneg ha (size_pos A).le),
    mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ size A-2)]

/-- The pair c,v are lower endpoints after division by a million
in margin_cap.hpp. The last comparison is the unrounded test b/a. -/
def CapCheck (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) (a : ℝ) :=
  ∃ c v : ℝ, 0 < c ∧ c ≤ fieldSlope A n ∧ 0 < v ∧ v ≤ slope A n ∧
    (size A-2)*(c*v*size A) ≤ a*size A*(c*v*size A-(n+size A*v))

theorem margin_cap (hn : 0 < n) {a : ℝ} (ha : 1 ≤ a)
    (hc : CapCheck A n a) : MarginBound A n a := by
  obtain ⟨c,v,hc,hu,hv,hw,ht⟩ := hc
  have hm := size_pos A
  have h₀ : 0 ≤ a := by linarith
  have h₁ : 0 ≤ (a-1)*size A+2 := by
    exact add_nonneg (mul_nonneg (by linarith) hm.le) (by norm_num)
  have hs := margin_simple A hn
  have hh : slope A n + n*u A = maxMean (uniform A) n := by
    change maxMean (uniform A) n - n*u A + _ = _
    ring
  have hg : v*gapMean A n ≤ v+n*u A := by
    apply le_of_mul_le_mul_left _ (slope_pos (A:=A) hn)
    have hj := mul_le_mul_of_nonneg_right hw (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
      (u_pos A).le)
    linarith only [mul_le_mul_of_nonneg_left hs hv.le, hj,congrArg (fun t : ℝ => v*t) hh,
      mul_nonneg (mul_nonneg hv.le (u_pos A).le) (gap_nn A n)]
  have hq : size A*v*gapMean A n ≤ size A*v+n := by
    linarith only [mul_le_mul_of_nonneg_left hg hm.le,
      congrArg (fun t : ℝ => n*t) (size_u A)]
  have hl := mul_le_mul_of_nonneg_left hu (mul_nonneg h₁ (mul_pos hv hm).le)
  apply field_margin hn
  apply le_of_mul_le_mul_left _ (mul_pos hv hm)
  linarith only [hl,ht,mul_le_mul_of_nonneg_left hq (mul_nonneg h₀ hm.le)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.margin_anchor
#print axioms Votes.Phase.Sparse.margin_cap
