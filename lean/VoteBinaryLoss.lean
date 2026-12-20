import VoteBinaryShape
import VoteRayValue
open Finset Function
noncomputable section
namespace Votes
namespace Binary
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}
variable {a b : A}

open Ray
variable [Nontrivial A]

theorem hazard_order (hm : Fintype.card A = 2) (n : ℕ)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    density n x * (1-response (P A (n+1)) y) ≤
      density n y * (1-response (P A (n+1)) x) := by
  let c := slope A (n+1)
  have hc : 0 < c := slope_pos (Nat.succ_pos _)
  let F := response (P A (n+1))
  let f (z : ℝ) := density n y * (1-F (x+z)) - density n x * (1-F (y+z))
  let g (z : ℝ) := density n y * (-(density n (x+z)*c)) -
      density n x * (-(density n (y+z)*c))
  have hd (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) (1-y)) :
      HasDerivAt f (g z) z := by
    have h (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ y) :
        HasDerivAt (fun t => 1-F (u+t)) (-(density n (u+z)*c)) z :=
      ((response_slope hm (add_nonneg hu hz.1) (show u+z ≤ 1 by linarith [hz.2]) n).comp_const_add u z).const_sub 1
    exact ((h x hx hxy).const_mul _).sub ((h y (hx.trans hxy) le_rfl).const_mul _)
  have ht : AntitoneOn f (Set.Icc 0 (1-y)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=g) (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro z hz
    have hz' : z ∈ Set.Icc (0:ℝ) (1-y) := interior_subset hz
    unfold g
    linarith only [mul_le_mul_of_nonneg_right
      (density_ratio hx hxy hz'.1 (by linarith [hz'.2]) n) hc.le]
  have h1 : 0 ≤ 1-y := by linarith
  have h2 : 0 ≤ 1-F (x+(1-y)) := by
    rcases hxy.eq_or_lt with e|e
    · subst x;unfold F
      rw [add_sub_cancel,endpoint (Nat.succ_pos _),sub_self]
    exact (fail_pos (Nat.succ_pos _) (add_nonneg hx h1) (by linarith)).le
  have h3 : 0 ≤ f (1-y) := by
    unfold f F
    rw [add_sub_cancel,endpoint (Nat.succ_pos _),sub_self,mul_zero,sub_zero]
    exact mul_nonneg (bounds ⟨hx.trans hxy,hy.le⟩ n).1 h2
  have hh := h3.trans (ht (Set.left_mem_Icc.mpr h1) (Set.right_mem_Icc.mpr h1) h1)
  unfold f F at hh
  rwa [add_zero,add_zero,sub_nonneg] at hh

theorem loss (hm : Fintype.card A = 2) (hn : 0 < n) : LogLoss A n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let c := slope A (n+1)
  let F := response (P A (n+1))
  let f (z : ℝ) := Real.log (1-F z)
  have hd (z : ℝ) (hz : z ∈ Set.Ico (0:ℝ) 1) :
      HasDerivAt f (-(density n z*c)/(1-F z)) z :=
    ((response_slope hm hz.1 hz.2.le n).const_sub 1).log (fail_pos hn hz.1 hz.2).ne'
  apply AntitoneOn.concaveOn_of_deriv (f:=f) (convex_Ico _ _)
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
  intro x hx y hy hxy
  have hx' : x ∈ Set.Ico (0:ℝ) 1 := interior_subset hx
  have hy' : y ∈ Set.Ico (0:ℝ) 1 := interior_subset hy
  rw [(hd x hx').deriv,(hd y hy').deriv,div_le_div_iff₀
    (fail_pos hn hy'.1 hy'.2) (fail_pos hn hx'.1 hx'.2)]
  unfold c
  linarith only [mul_le_mul_of_nonneg_right
    (hazard_order hm n hx'.1 hxy hy'.2) (slope_pos (A:=A) hn).le]

end Binary
end Votes
#print axioms Votes.Binary.loss
