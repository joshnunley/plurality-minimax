import VoteBayes
import VoteNecessary
import Mathlib.Analysis.Calculus.Deriv.Slope
open Filter Topology

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

variable [Nonempty A]

/-- With a positive lead, even the averaged comparison against the
distinguished name is a lower bound against every rule. -/
theorem trial_bound {S : Rule A n} {B d h : ℝ} (hd : 0 ≤ d)
    (hb : Bounds S d B) (hh : 0 ≤ h) (hv : ∀ i j : A, 0 ≤ lead i h j) :
    trial (plurality (A := A) (n := n)) d h ≤ B := by
  have he (i : A) : risk (plurality (n := n)) (lead i h) d i ≤ B := by
    let p : Dist A := ⟨lead i h, hv i, lead_total i _⟩
    apply lead_bound hd hb p i
    intro j
    change lead i h j ≤ lead i h i
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hh
    apply sub_le_sub _ le_rfl
    have hp : (pure i).val i = 1 := by simp [pure]
    rw [hp]
    exact dist_le_one _ _
  rw [trial_identity]
  calc
    _ ≤ u A * ∑ _ : A, B := mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => he i) (u_pos A).le
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_comm (u A)]
      change size A * u A * B = _
      rw [size_u, one_mul]

variable [Nontrivial A]

/-- A single positive gap works simultaneously against all randomized rules.
This rules out even a sequence whose worst-risk bounds decrease to the benchmark. -/
theorem uniform_gap (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d) (hc : d < cutoff A n) :
    ∃ g : ℝ, bench A d < g ∧ ∀ (S : Rule A n) (B : ℝ), Bounds S d B → g ≤ B := by
  let R := plurality (n := n) (A := A)
  have hp : 0 < 1 - u A - d * advantage R := by
    rw [(advantage_eq_iff R).mpr plurality_top]
    exact sub_pos.mpr ((lt_div_iff₀ (slope_pos hn)).mp hc)
  have hs := (trial_deriv R d).tendsto_slope_zero_right.eventually (lt_mem_nhds hp)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hva := (lead_valid (A := A)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t, ht, hv, hs'⟩ := (hpos.and (hva.and hs)).exists
  refine ⟨trial R d t, ?_, fun S _ hb => trial_bound hd hb ht.le hv⟩
  change 0 < t⁻¹ • (trial R d (0 + t) - trial R d 0) at hs'
  rw [zero_add, trial_zero, smul_eq_mul] at hs'
  exact sub_pos.mp (pos_of_mul_pos_right hs' (inv_pos.mpr ht).le)

end Votes

#print axioms Votes.trial_bound
#print axioms Votes.uniform_gap
