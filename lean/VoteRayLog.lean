import VoteRay
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Finset Function
noncomputable section
namespace Votes
namespace Ray
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

open Real

def LogLoss (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) : Prop :=
  ConcaveOn ℝ (Set.Ico (0:ℝ) 1) (fun h => log (1 - response (P A n) h))

variable {d : ℝ} {s : Set ℝ}

theorem log_form (hn : 0 < n) {h : ℝ} (hh : h ∈ Set.Ico (0:ℝ) 1) (hd : 0 < d+h) :
    log (trial (P A n) d h) = log (d+h) + log (1 - response (P A n) h) :=
  Real.log_mul hd.ne' (fail_pos hn hh.1 hh.2).ne'

theorem strict (hn : 0 < n) (hl : LogLoss A n)
    (hs : Convex ℝ s) (hi : s ⊆ Set.Ico (0:ℝ) 1) (hd : ∀ x ∈ s, 0 < d+x) :
    StrictConcaveOn ℝ s (fun h => log (trial (P A n) d h)) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hz := hs hx hy ha.le hb.le hab
  dsimp only
  rw [log_form hn (hi hx) (hd x hx), log_form hn (hi hy) (hd y hy),
    log_form hn (hi hz) (hd _ hz)]
  have ht := strictConcaveOn_log_Ioi.2 (hd x hx) (hd y hy)
    (show d + x ≠ d + y from fun h => hxy (add_left_cancel h)) ha hb hab
  have hw := hl.2 (hi hx) (hi hy) ha.le hb.le hab
  have he : a • (d + x) + b • (d + y) = d + (a • x + b • y) := by
    simp only [smul_eq_mul]
    linarith only [congrArg (fun z : ℝ => z*d) hab]
  rw [he] at ht
  simp only [smul_eq_mul] at ht hw ⊢
  linarith only [ht, hw]

theorem exact_tangent (hn : 0 < n) (hl : LogLoss A n) {h : ℝ}
    (hh : h ∈ Set.Ioo (0:ℝ) 1) :
    trial (P A n) (cutoff A n) h < bench A (cutoff A n) := by
  let c := cutoff A n
  have hc : 0 < c := cutoff_pos hn
  have hb : 0 < bench A c := mul_pos hc (sub_pos.mpr (u_lt_one A))
  have hx : 0 < trial (P A n) c 0 := by rw [trial_zero]; exact hb
  have hy : 0 < trial (P A n) c h := mul_pos (add_pos hc hh.1) (fail_pos hn hh.1.le hh.2)
  have hs := strict hn hl (convex_Ico (0:ℝ) 1) (Set.Subset.refl _)
    (d := c) (fun _ hq => add_pos_of_pos_of_nonneg hc hq.1)
  have hd : HasDerivAt (trial (P A n) c) 0 0 := by
    apply (trial_deriv (P A n) c).congr_deriv
    rw [(advantage_eq_iff _).mpr plurality_top]
    unfold c cutoff
    rw [div_mul_cancel₀ _ (slope_pos hn).ne', sub_self]
  have hz := hs.slope_lt_of_hasDerivAt (show (0:ℝ) ∈ Set.Ico (0:ℝ) 1 from
    ⟨le_rfl,zero_lt_one⟩) (show h ∈ Set.Ico (0:ℝ) 1 from ⟨hh.1.le,hh.2⟩)
      hh.1 (hd.log hx.ne')
  rw [slope_def_field, zero_div, sub_zero, div_lt_iff₀ hh.1, zero_mul, sub_lt_zero] at hz
  have hq := (Real.log_lt_log_iff hy hx).mp hz
  rw [trial_zero] at hq
  exact hq

end Ray
end Votes

#print axioms Votes.Ray.strict
#print axioms Votes.Ray.exact_tangent

