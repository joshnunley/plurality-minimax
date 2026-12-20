import VoteNecessary
import VoteNoise
open Filter Topology

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

variable [Nonempty A] {a b d : ℝ}

/-- A fixed reporting channel, followed by rule R. Bounds refer to the true
shares, not the law of the reports. -/
def accurate (R : Rule A n) (d : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :=
  Bounds (precompose R (replace a ha hb)) d (bench A d)

theorem reported_equation (R : Rule A n) (ha : 0 < a) (hb : a ≤ 1)
    (h : accurate R d ha.le hb) : a * d * advantage R = 1 - u A := by
  have hv : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : A, 0 ≤ lead i (t / a) j := by
    have ht : Tendsto (fun t : ℝ => t / a) (𝓝 0) (𝓝 0) := by
      simpa only [zero_div, id_eq] using! (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).div_const a
    exact ht.eventually (lead_valid (A := A))
  have hm : IsLocalMax (trial R (a * d)) 0 := by
    filter_upwards [hv] with t ok
    have hi (i : A) : risk R (lead i t) (a * d) i ≤ bench A (a * d) := by
      let p : Dist A := ⟨lead i (t / a), ok i, lead_total i _⟩
      have hc : (channel (replace a ha.le hb) p).val = lead i t := by
        funext j
        rw [replace_val]
        change a * lead i (t / a) j + (1 - a) * u A = lead i t j
        unfold lead
        field_simp
        ring
      rw [← hc, risk_transport, bench, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h p i) ha.le
    rw [trial_identity, trial_zero]
    calc
      _ ≤ u A * ∑ _ : A, bench A (a * d) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hi i) (u_pos A).le
      _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_comm (u A)]
        change size A * u A * bench A (a * d) = _
        rw [size_u, one_mul]
  exact (sub_eq_zero.mp (hm.hasDerivAt_eq_zero (trial_deriv R (a * d)))).symm

variable [Nontrivial A]

theorem reported_lower (hn : 0 < n) (hd : 0 ≤ d) {R : Rule A n}
    (ha : 0 < a) (hb : a ≤ 1) (h : accurate R d ha.le hb) :
    cutoff A n ≤ a * d := by
  apply (div_le_iff₀ (slope_pos hn)).mpr
  rw [← reported_equation R ha hb h]
  exact mul_le_mul_of_nonneg_left (advantage_le R) (mul_nonneg ha.le hd)

theorem reported_rigidity (hn : 0 < n) {R : Rule A n}
    (ha : 0 < a) (hb : a ≤ 1) (h : accurate R d ha.le hb)
    (he : a * d = cutoff A n) : top R := by
  have hx := reported_equation R ha hb h
  rw [he] at hx
  apply (advantage_eq_iff R).mp
  apply mul_left_cancel₀ (cutoff_pos (A := A) hn).ne'
  rw [hx, cutoff, div_mul_cancel₀ _ (slope_pos hn).ne']

theorem randomized_response (hn : 0 < n) (hd : 0 ≤ d) (ha : 0 < a) (hb : a ≤ 1)
    (hf : Bounds (plurality (A := A) (n := n)) (cutoff A n) (bench A (cutoff A n))) :
    (∃ R : Rule A n, accurate R d ha.le hb) ↔ cutoff A n ≤ a * d := by
  constructor
  · rintro ⟨R, hR⟩
    exact reported_lower hn hd ha hb hR
  · intro he
    obtain ⟨h₀, h₁, hB, _⟩ := above (cutoff_pos hn) he hf
    refine ⟨precompose plurality (replace (cutoff A n / (a * d)) h₀ h₁), ?_⟩
    apply scale_rule ha hb
    rw [bench, ← mul_assoc]
    exact hB

theorem unknown_noise (R : Rule A n) (ha : 0 < a) (ha' : a ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1)
    (h : accurate R d ha.le ha') (h' : accurate R d hb.le hb') : a = b := by
  have hx := reported_equation R ha ha' h
  have hy := reported_equation R hb hb' h'
  rw [mul_assoc] at hx hy
  have hn : d * advantage R ≠ 0 := by
    intro he
    rw [he, mul_zero] at hx
    exact (sub_pos.mpr (u_lt_one A)).ne hx
  exact mul_right_cancel₀ hn (hx.trans hy.symm)

end Votes

#print axioms Votes.reported_equation
#print axioms Votes.reported_rigidity
#print axioms Votes.randomized_response
#print axioms Votes.unknown_noise
