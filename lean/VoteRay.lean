import VoteTiny
import VoteGap
import VoteFinite

open Finset Function
noncomputable section
namespace Votes
namespace Ray
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

abbrev P (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :=
  plurality (A := A) (n := n)

/-- Exclude all non-ray maximizers *only* when they beat the benchmark.
The three-name proof must supply this hypothesis through the cutoff. -/
def Exclusion (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ d : ℝ, 0 ≤ d → d ≤ cutoff A n → ∀ (p : Dist A) i,
    Worst (P A n) d p i → bench A d < risk (P A n) p.val d i →
    ∃ h ∈ Set.Ioo (0:ℝ) 1, p.val = lead i h

theorem same_law (i j : A) {h : ℝ} (hl : 0 ≤ h) (hr : h ≤ 1) :
    law (P A n) (lead i h) i = law (P A n) (lead j h) j := by
  let e := Equiv.swap i j
  have hij : e i = j := Equiv.swap_apply_left i j
  have he : (pull (lineDist j h hl hr) e).val = lead i h := by
    funext k
    change lead j h (e k) = lead i h k
    simp only [lead, pure, ← hij, e.injective.eq_iff]
  rw [← he, law_label, hij]; rfl

theorem on_ray (i : A) {h : ℝ} (hl : 0 ≤ h) (hr : h ≤ 1) :
    response (P A n) h = law (P A n) (lead i h) i := by
  have he := sum_congr (s₁ := univ) rfl fun j _ => same_law (n := n) j i hl hr
  rw [response, he, sum_const, nsmul_eq_mul, card_univ, ← mul_assoc,
    mul_comm (u A), show (Fintype.card A : ℝ) * u A = 1 from size_u A, one_mul]

theorem formula (i : A) (d : ℝ) {h : ℝ} (hl : 0 ≤ h) (hr : h ≤ 1) :
    risk (P A n) (lead i h) d i = trial (P A n) d h := by
  rw [lead_risk, trial, on_ray i hl hr]

theorem fail_pos (hn : 0 < n) {h : ℝ} (hl : 0 ≤ h) (hr : h < 1) :
    0 < 1 - response (P A n) h := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne A
  let p := lineDist i h hl hr.le
  let z : Sample A n := fun _ => j
  have hw : winners z = {j} := by
    apply exact_winners z _ n (singleton_nonempty _)
    · simp [count, z]
    · intro a ha
      simp only [mem_singleton] at ha
      simpa [count, z, Ne.symm ha] using hn
  have hp : 0 < p.val j := by
    have he : p.val j = (1 - h) * u A := by simp [p,lineDist,lead,pure,hij]; ring
    rw [he]; exact mul_pos (sub_pos.mpr hr) (u_pos A)
  have hx : 0 < law (P A n) p.val j := by
    have hm : 0 < mass p.val z := prod_pos fun _ _ => hp
    have hv : (P A n z).val j = 1 := by simp [P, plurality, hw]
    refine lt_of_lt_of_le (show 0 < mass p.val z * (P A n z).val j from
      mul_pos hm (by rw [hv]; norm_num)) ?_
    exact single_le_sum (f := fun x => mass p.val x * (P A n x).val j)
      (fun x _ => mul_nonneg (mass_nn p x) ((P A n x).nn _)) (mem_univ z)
  have hs : ∑ a ∈ ({i,j} : Finset A), law (P A n) p.val a ≤ ∑ a, law (P A n) p.val a :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => law_nn _ _ _
  rw [sum_insert (by simpa using hij : i ∉ ({j} : Finset A)), sum_singleton,
    sum_law _ _ p.total] at hs
  rw [on_ray i hl hr.le]
  change 0 < 1 - law (P A n) p.val i
  linarith

theorem trial_le {d B h : ℝ} (hd : 0 ≤ d) (hh : h ∈ Set.Icc (0:ℝ) 1)
    {R : Rule A n} (hb : Bounds R d B) : trial (P A n) d h ≤ B :=
  trial_bound hd hb hh.1 fun i => (lineDist i _ hh.1 hh.2).nn

end Ray
end Votes
#print axioms Votes.Ray.formula
#print axioms Votes.Ray.fail_pos

