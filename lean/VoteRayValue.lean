import VoteRayLog

open Finset Function
noncomputable section
namespace Votes
namespace Ray
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

variable {d : ℝ}

/-- Each profile on the ray is a lower bound, even at h=0 or h=1. -/
theorem max_of_value (hd : 0 ≤ d) {B : ℝ} (hb : Value A n d B)
    {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1) : trial (P A n) d h ≤ B := by
  obtain ⟨R,hr⟩ := hb.1
  exact trial_le hd hh hr

theorem unique_margin (hn : 0 < n) (hl : LogLoss A n) (hd : 0 ≤ d)
    {x y : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hbx : Value A n d (trial (P A n) d x)) (hby : Value A n d (trial (P A n) d y)) :
    x = y := by
  by_contra hxy
  have hs := strict hn hl (convex_Ioo (0:ℝ) 1) Set.Ioo_subset_Ico_self
    (d := d) (fun _ h => add_pos_of_nonneg_of_pos hd h.1)
  have ha : 0 < (1:ℝ)/2 := by norm_num
  have hb : (1:ℝ)/2 + 1/2 = 1 := by norm_num
  have hm := hs.1 hx hy ha.le ha.le hb
  have hz := hs.2 hx hy hxy ha ha hb
  have hp {t : ℝ} (h : t ∈ Set.Ioo (0:ℝ) 1) : 0 < trial (P A n) d t :=
    mul_pos (add_pos_of_nonneg_of_pos hd h.1) (fail_pos hn h.1.le h.2)
  have hb' := Set.Ioo_subset_Icc_self hm
  have h₁ := Real.log_le_log (hp hm) (max_of_value hd hbx hb')
  have h₂ := Real.log_le_log (hp hm) (max_of_value hd hby hb')
  simp only [smul_eq_mul] at hz h₁ h₂
  linarith

theorem benchmark_at (hn : 0 < n) (hl : LogLoss A n) (ex : Exclusion A n) :
    Bounds (P A n) (cutoff A n) (bench A (cutoff A n)) := by
  obtain ⟨p,i,hw⟩ := worst_exists (P A n) (cutoff A n)
  intro q j
  refine (hw q j).trans ?_
  by_contra! he
  obtain ⟨h,hh,eq⟩ := ex _ (cutoff_pos hn).le le_rfl p i hw he
  rw [eq, formula i _ hh.1.le hh.2.le] at he
  exact (exact_tangent hn hl hh).not_ge he.le

theorem rules (hn : 0 < n) (hl : LogLoss A n) (ex : Exclusion A n) :
    TwoRegimes A n (cutoff A n) := by
  refine assemble hn (benchmark_at hn hl ex) ?_
  intro d hd hc
  apply minimax_of_exclusion hd
  intro p i hw he
  obtain ⟨h,hh,eq⟩ := ex _ hd hc p i hw he
  intro j
  rw [eq]
  exact line_leads i hh.1.le hh.2.le j

theorem exact_below (hn : 0 < n) (hl : LogLoss A n) (ex : Exclusion A n)
    (hd : 0 ≤ d) (hc : d < cutoff A n) :
    ∃! h : ℝ, h ∈ Set.Ioo (0:ℝ) 1 ∧ Value A n d (trial (P A n) d h) := by
  obtain ⟨p,i,hw⟩ := worst_exists (P A n) d
  obtain ⟨q,j,hq⟩ := impossible_below hn (P A n) hd hc
  obtain ⟨h,hh,eq⟩ := ex d hd hc.le p i hw (hq.trans_le (hw q j))
  have hv : Value A n d (trial (P A n) d h) := by
    have hr : risk (P A n) p.val d i = trial (P A n) d h := by
      rw [eq, formula i _ hh.1.le hh.2.le]
    refine ⟨⟨P A n, ?_⟩, fun S _ hb => trial_le hd (Set.Ioo_subset_Icc_self hh) hb⟩
    rw [← hr]; exact hw
  refine ⟨h,⟨hh,hv⟩,?_⟩
  rintro x ⟨hx,hv'⟩
  exact unique_margin hn hl hd hx hh hv' hv

theorem exact_above (hn : 0 < n) (hl : LogLoss A n) (ex : Exclusion A n)
    (hc : cutoff A n ≤ d) : Value A n d (trial (P A n) d 0) := by
  rw [trial_zero]
  obtain ⟨ha,hb,hr,_⟩ := (rules hn hl ex).above d hc
  exact ⟨⟨_,hr⟩, fun _ _ => benchmark⟩

/-- Both the rule and the scalar maximum at every nonnegative ambiguity.
The two general hypotheses are the shape of exceptional maximizers and
log-concavity of the equal-rival probability of losing. -/
theorem decision (hn : 0 < n) (hl : LogLoss A n) (ex : Exclusion A n) :
    TwoRegimes A n (cutoff A n) ∧
    ∀ d : ℝ, 0 ≤ d → ∃ h ∈ Set.Icc (0:ℝ) 1,
      Value A n d (trial (P A n) d h) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, trial (P A n) d t ≤ trial (P A n) d h := by
  refine ⟨rules hn hl ex, ?_⟩
  intro d hd
  rcases lt_or_ge d (cutoff A n) with hc|hc
  · obtain ⟨h,⟨hh,hb⟩,_⟩ := exact_below hn hl ex hd hc
    exact ⟨h, Set.Ioo_subset_Icc_self hh, hb, fun _ => max_of_value hd hb⟩
  have hb := exact_above hn hl ex hc
  exact ⟨0,⟨le_rfl,zero_le_one⟩,hb,fun _ => max_of_value hd hb⟩

end Ray
end Votes
#print axioms Votes.Ray.unique_margin
#print axioms Votes.Ray.exact_below
#print axioms Votes.Ray.decision

