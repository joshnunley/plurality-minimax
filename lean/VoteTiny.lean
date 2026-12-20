import VoteVariance
import VoteRivals

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

variable [Nonempty A]

def lineDist (i : A) (h : ℝ) (hl : 0 ≤ h) (hr : h ≤ 1) : Dist A where
  val := lead i h
  nn j := by
    have ht : lead i h j = (1 - h) * u A + h * (pure i).val j := by unfold lead; ring
    rw [ht]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr) (u_pos A).le)
      (mul_nonneg hl ((pure i).nn _))
  total := lead_total i h

theorem line_leads (i : A) {h : ℝ} (hl : 0 ≤ h) (hr : h ≤ 1) :
    Leads (lineDist i h hl hr) i := by
  intro j
  change lead i h j ≤ lead i h i
  have hx := dist_le_one (pure i) j
  have hi : (pure i).val i = 1 := by simp [pure]
  unfold lead
  rw [hi]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hx le_rfl) hl)

omit [Nonempty A] in
theorem line_dot (i : A) (h : ℝ) (p : Dist A) :
    ∑ j, p.val j * lead i h j = (1 - h) * u A + h * p.val i := by
  have he (j : A) : p.val j * lead i h j =
      p.val j * ((1 - h) * u A) + h * (p.val j * (pure i).val j) := by
    unfold lead; ring
  simp only [he, sum_add_distrib, ← sum_mul, ← mul_sum, p.total, one_mul]
  simp [pure, mul_ite]

def tinyValue (A : Type) [Fintype A] (d : ℝ) := (1 - u A) * ((1 + d) / 2) ^ 2

/-- Completing the square identifies the entire short-sample regret
surface. The unique maximizer for a given comparator has full support. -/
theorem tiny_deficit {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1)
    (hlaw : ∀ (p : Dist A) (i : A), law (plurality (n := n)) p.val i = p.val i)
    (p : Dist A) (i : A) :
    tinyValue A d - risk (plurality (n := n)) p.val d i =
      ∑ j, (p.val j - lead i ((1 - d) / 2) j) ^ 2 := by
  let h := (1 - d) / 2
  let q := lineDist i h (by unfold h; linarith) (by unfold h; linarith)
  have hs (j : A) : (p.val j - lead i h j) ^ 2 =
      p.val j * p.val j - 2 * (p.val j * lead i h j) + q.val j * lead i h j := by
    change _ = _ + lead i h j * lead i h j
    ring
  have hi : q.val i = u A + h * (1 - u A) := by simp [q, lineDist, lead, pure]
  change _ = ∑ j, (p.val j - lead i h j) ^ 2
  simp only [hs, sum_add_distrib, sum_sub_distrib, ← mul_sum, line_dot, hi, risk, hlaw]
  unfold tinyValue h
  ring

theorem short_value {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1)
    (hlaw : ∀ (p : Dist A) (i : A), law (plurality (n := n)) p.val i = p.val i) :
    Value A n d (tinyValue A d) ∧
      ∀ (p : Dist A) (i : A), risk (plurality (n := n)) p.val d i = tinyValue A d ↔
        p.val = lead i ((1 - d) / 2) := by
  have he (p : Dist A) (i : A) : risk (plurality (n := n)) p.val d i = tinyValue A d ↔
        p.val = lead i ((1 - d) / 2) := by
    rw [eq_comm, ← sub_eq_zero, tiny_deficit hd hu hlaw,
      sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), funext_iff]
    simp [sub_eq_zero]
  refine ⟨⟨⟨plurality, ?_⟩, ?_⟩, he⟩
  · intro p i
    rw [← sub_nonneg, tiny_deficit hd hu hlaw]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · intro S B hb
    obtain ⟨i⟩ := ‹Nonempty A›
    have h₀ : 0 ≤ (1 - d) / 2 := by linarith
    have h₁ : (1 - d) / 2 ≤ 1 := by linarith
    let p := lineDist i _ h₀ h₁
    rw [← (he p i).mpr rfl]
    exact lead_bound hd hb p i (line_leads i h₀ h₁)

omit [DecidableEq A] in
theorem one_value {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) :
    Value A 1 d (tinyValue A d) := by classical exact (short_value hd hu one_law).1

omit [DecidableEq A] in
theorem two_value {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1) :
    Value A 2 d (tinyValue A d) := by classical exact (short_value hd hu two_law).1

end Votes

#print axioms Votes.short_value
#print axioms Votes.one_value
#print axioms Votes.two_value
