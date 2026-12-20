import VotePivots
import VoteRivals
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {n : ℕ}

theorem loss_nn (p : Dist A) {a b : A} (hne : b ≠ a) : 0 ≤ pivot p n a b :=
  sub_nonneg.mpr (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (other_vote x hne) (mass_nn p x))

theorem loss_absent (hn : 0 < n) (p : Dist A) {a b : A} (hne : b ≠ a)
    (hb : p.val b = 0) : pivot p n a b = 0 := by
  apply le_antisymm _ (loss_nn p hne)
  unfold pivot
  rw [inactive hn p hb]
  exact sub_nonpos.mpr (sum_nonneg fun x _ => mul_nonneg (mass_nn p x) (Dist.nn _ _))

omit [Nonempty A] in
theorem one_exchange (p : Dist A) (x : Sample A n) {a b : A}
    (h : b ≠ a) (hc : count x b = count x a + 1) :
    p.val b * mass p.val (label (Equiv.swap a b) x) = p.val a * mass p.val x := by
  let q := pull p (Equiv.swap a b)
  have decomp (r : Dist A) :
      mass r.val x = (r.val a ^ count x a * r.val b ^ count x b) *
        ∏ i ∈ (univ.erase a).erase b, r.val i ^ count x i := by
    rw [mass_counts, ← mul_prod_erase univ _ (mem_univ a),
      ← mul_prod_erase (univ.erase a) _ (mem_erase.mpr ⟨h, mem_univ b⟩), mul_assoc]
  have hr : (∏ i ∈ (univ.erase a).erase b, q.val i ^ count x i) =
      ∏ i ∈ (univ.erase a).erase b, p.val i ^ count x i := by
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨hb, ha⟩ := mem_erase.mp hi
    simp only [q, pull, Equiv.swap_apply_of_ne_of_ne (mem_erase.mp ha).1 hb]
  change p.val b * mass q.val x = _
  rw [decomp q, decomp p, hr, hc]
  simp only [q, pull, Equiv.swap_apply_left, Equiv.swap_apply_right, pow_succ]
  ring

theorem harm_support (x : Sample A n) {a b : A} (hne : b ≠ a)
    (hx : harm x a b ≠ 0) : count x a ≤ count x b ∧ count x b ≤ count x a + 1 := by
  have hb : b ∈ winners x := by
    by_contra hb
    have hg := other_vote x hne
    rw [loser_zero hb] at hg
    exact hx (sub_eq_zero.mpr ((loser_zero hb).trans (hg.antisymm (Dist.nn _ _)).symm))
  refine ⟨(win_iff _ _).mp hb a, ?_⟩
  by_contra! h
  have he : winners (addVote a x) = winners x := by
    ext j
    have hm := (win_iff _ _).mp hb
    simp only [win_iff, count_add]
    constructor
    · intro hj l
      specialize hj b
      rw [if_neg hne.symm] at hj
      have := hm l
      split at hj <;> subst_vars <;> omega
    · intro hj l
      have h1 := hj b
      have h2 := hj l
      split_ifs <;> subst_vars <;> omega
  exact hx (by simp [harm,plurality,he])

/-- Off-diagonal weighted flow goes from a larger share to a smaller one.
The one-vote deficits cancel sample by sample after exchanging labels. -/
theorem flow (p : Dist A) {a b : A} (h : p.val b ≤ p.val a) :
    p.val b * pivot p n b a ≤ p.val a * pivot p n a b := by
  by_cases hne : b = a
  · subst b; exact le_rfl
  have hl (r s : A) : pivot p n r s = ∑ x : Sample A n, mass p.val x * harm x r s := by
    simp only [pivot, law, added, harm, mul_sub, sum_sub_distrib]
  rw [hl,hl,mul_sum,mul_sum]
  let e : Equiv.Perm (Sample A n) := label (Equiv.swap a b)
  rw [← Equiv.sum_comp e (fun x => p.val b * (mass p.val x * harm x b a))]
  apply sum_le_sum
  intro x _
  have hf : harm (e x) b a = harm x a b := by
    simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using
      harm_label (Equiv.swap a b) x a b
  rw [hf,← mul_assoc,← mul_assoc]
  by_cases hz : harm x a b = 0
  · simp [hz]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (other_vote x hne))
  obtain ⟨h₁,h₂⟩ := harm_support x hne hz
  rcases h₁.eq_or_lt with ht|ht
  · exact mul_le_mul h (exchange p x ht.ge h) (mass_nn p _) (p.nn _)
  exact (one_exchange p x hne (by omega)).le

end Votes.Phase
#print axioms Votes.Phase.flow

