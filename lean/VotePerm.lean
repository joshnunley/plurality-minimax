import VoteCounts
import Mathlib.Data.Fintype.Perm

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

/-- Label a sample by a permutation. The corresponding pullback share
vector has probability p(π j) at j. -/
def label (π : Equiv.Perm A) : Equiv.Perm (Sample A n) :=
  Equiv.piCongrRight (fun _ => π)

def pull (p : Dist A) (π : Equiv.Perm A) : Dist A where
  val j := p.val (π j)
  nn _ := p.nn _
  total := (Equiv.sum_comp π p.val).trans p.total

omit [DecidableEq A] in
theorem mass_label (p : Dist A) (π : Equiv.Perm A) (x : Sample A n) :
    mass (pull p π).val x = mass p.val (label π x) := rfl

omit [Fintype A] in
theorem count_label (π : Equiv.Perm A) (x : Sample A n) (i : A) :
    count (label π x) (π i) = count x i := by
  change #{k | π (x k) = π i} = count x i
  simp [count]

theorem peak_label (π : Equiv.Perm A) (x : Sample A n) :
    peak (label π x) = peak x := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    obtain ⟨i, rfl⟩ := π.surjective j
    rw [count_label]; exact count_le x i
  · apply Finset.sup_le
    intro i _
    rw [← count_label π]
    exact count_le _ _

theorem winner_label (π : Equiv.Perm A) (x : Sample A n) (i : A) :
    π i ∈ winners (label π x) ↔ i ∈ winners x := by
  simp [winners, peak_label, count_label]

theorem card_label (π : Equiv.Perm A) (x : Sample A n) :
    (winners (label π x)).card = (winners x).card := by
  unfold winners
  rw [card_filter, card_filter]
  symm
  refine Fintype.sum_equiv π _ _ fun i => ?_
  simp only [peak_label, count_label]

theorem plurality_label [Nonempty A] (π : Equiv.Perm A) (x : Sample A n) (i : A) :
    (plurality (label π x)).val (π i) = (plurality x).val i := by
  simp only [plurality, winner_label, card_label]

theorem law_label [Nonempty A] (π : Equiv.Perm A) (p : Dist A) (i : A) :
    law (plurality (n := n)) (pull p π).val i =
      law (plurality (n := n)) p.val (π i) := by
  refine Fintype.sum_equiv (label π) _ _ fun x => ?_
  rw [mass_label, plurality_label]

theorem risk_label [Nonempty A] (π : Equiv.Perm A) (p : Dist A) (d : ℝ) (i : A) :
    risk (plurality (n := n)) (pull p π).val d (π.symm i) =
      risk (plurality (n := n)) p.val d i := by
  have he : ∑ j, (pull p π).val j * law (plurality (n := n)) (pull p π).val j =
      ∑ j, p.val j * law (plurality (n := n)) p.val j := by
    refine Fintype.sum_equiv π _ _ fun j => ?_
    rw [law_label]; rfl
  unfold risk
  rw [he, law_label, Equiv.apply_symm_apply]
  simp only [pull, Equiv.apply_symm_apply]

theorem mass_counts (p : A → ℝ) (x : Sample A n) :
    mass p x = ∏ i, p i ^ count x i := by
  unfold mass
  rw [← prod_fiberwise univ x (fun k => p (x k))]
  refine prod_congr rfl fun i _ => ?_
  unfold count
  rw [← prod_const]
  exact prod_congr rfl fun k hk => congrArg p (mem_filter.mp hk).2

/-- Interchanging the two shares can only decrease the likelihood if
the larger share is paired with the larger count. This includes zero shares. -/
theorem exchange (p : Dist A) (x : Sample A n) {a b : A}
    (hc : count x b ≤ count x a) (hp : p.val b ≤ p.val a) :
    mass (pull p (Equiv.swap a b)).val x ≤ mass p.val x := by
  by_cases hab : b = a
  · subst b; simp [pull, Equiv.swap_self]
  let q := pull p (Equiv.swap a b)
  have decomp (r : Dist A) :
      mass r.val x = (r.val a ^ count x a * r.val b ^ count x b) *
        ∏ i ∈ (univ.erase a).erase b, r.val i ^ count x i := by
    rw [mass_counts, ← mul_prod_erase univ _ (mem_univ a),
      ← mul_prod_erase (univ.erase a) _ (mem_erase.mpr ⟨hab, mem_univ b⟩), mul_assoc]
  have hr : (∏ i ∈ (univ.erase a).erase b, q.val i ^ count x i) =
      ∏ i ∈ (univ.erase a).erase b, p.val i ^ count x i := by
    refine prod_congr rfl fun i hi => ?_
    obtain ⟨hb, ha⟩ := mem_erase.mp hi
    simp only [q, pull, Equiv.swap_apply_of_ne_of_ne (mem_erase.mp ha).1 hb]
  change mass q.val x ≤ _
  rw [decomp q, decomp p, hr]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => pow_nonneg (p.nn i) _)
  simp only [q, pull, Equiv.swap_apply_left, Equiv.swap_apply_right]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hc
  rw [hk, pow_add, pow_add, mul_right_comm, mul_right_comm (p.val a ^ count x b),
    mul_comm (p.val b ^ count x b) (p.val a ^ count x b)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p.nn b) hp _)
    (mul_nonneg (pow_nonneg (p.nn _) _) (pow_nonneg (p.nn _) _))

end Votes

#print axioms Votes.exchange
#print axioms Votes.risk_label
