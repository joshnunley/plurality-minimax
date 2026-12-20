import VoteBudget

open Finset Function
noncomputable section
namespace Votes.Caps

variable {g h k l : ℕ}

theorem flat_cases (hg : 1 ≤ g) (hgl : g ≤ l) : 0 ≤ flatBudget g l := by
  rcases hg.eq_or_lt with he|he
  · subst g
    by_cases hl : l = 1
    · subst l;norm_num [flatBudget,allowance]
    have hu : (2:ℝ) ≤ l := by exact_mod_cast (by omega : 2 ≤ l)
    simpa using flat_one (sub_nonneg.mpr hu)
  have hv : (2:ℝ) ≤ g := by exact_mod_cast (by omega : 2 ≤ g)
  have hw : (g:ℝ) ≤ l := Nat.cast_le.mpr hgl
  simpa using flat_two (sub_nonneg.mpr hv) (sub_nonneg.mpr hw)

theorem step_cases (hh : 1 ≤ h) (hg : 1 ≤ g) (hgl : g ≤ l)
    (he : ¬(h = 1 ∧ g = 1 ∧ l = 1)) : 0 ≤ stepBudget h g l := by
  have hu : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hv : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hw : (g:ℝ) ≤ l := Nat.cast_le.mpr hgl
  by_cases hh' : 2 ≤ h
  · have hu' : (2:ℝ) ≤ h := by exact_mod_cast hh'
    simpa using step_two (sub_nonneg.mpr hu') (sub_nonneg.mpr hv) (sub_nonneg.mpr hw)
  by_cases hg' : 2 ≤ g
  · have hv' : (2:ℝ) ≤ g := by exact_mod_cast hg'
    simpa using step_three (sub_nonneg.mpr hu) (sub_nonneg.mpr hv') (sub_nonneg.mpr hw)
  have hw' : 2+((g:ℝ)-1) ≤ l := by
    have : (g:ℝ)+1 ≤ l := by exact_mod_cast (by omega : g+1 ≤ l)
    linarith only [this]
  simpa using step_one (sub_nonneg.mpr hu) (sub_nonneg.mpr hv) (sub_nonneg.mpr hw')

end Votes.Caps
#print axioms Votes.Caps.flat_cases
#print axioms Votes.Caps.step_cases

