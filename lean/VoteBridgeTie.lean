import VoteTieReduce
import VoteTableCore

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

/-- At x = 1 the leader and the runner-up have the same share.
With only one exceptional name no step over zero names is needed. -/
theorem weak_of_core (hn : 0 < n) (hm : 3 ≤ Fintype.card A)
    (ht : Table.Core n) : OneWeak A n := by
  intro p a b e hp hea heb hw
  have hj : e ∈ rest b a := rest_iff.mpr ⟨hea,heb⟩
  let R := (p.val b)⁻¹
  have hr : 0 < R := inv_pos.mpr hp.2.1
  have hb : R*p.val b = 1 := inv_mul_cancel₀ hp.2.1.ne'
  have ha : R*p.val a = 1 := by rw [hp.2.2.1,hb]
  have hw₁ (i : A) (hi : i ∈ (rest b a).erase e) : R*p.val i = 1 := by
    rw [hw i (mem_erase.mp hi).1,hb]
  have hw' : ∀ i ∈ (rest b a).erase e, R*p.val i = 1 ∨ R*p.val i = 0 :=
    fun i hi => Or.inl (hw₁ i hi)
  have he : (↑(Table.units (fun i => R*p.val i) b a e) : ℝ) =
      ↑(Fintype.card A - 3 : ℕ) := by
    rw [←Table.units_sum hw',sum_congr rfl hw₁,sum_const,nsmul_eq_mul,mul_one,
      card_erase_of_mem hj,Table.rest_card hp.1]
    congr 1
  have hz : 0 ≤ R*p.val e := mul_nonneg hr.le (p.nn e)
  have hu : R*p.val e ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hp.2.2.2.1 e) hr.le).trans_eq hb
  have ht' := ht (Fintype.card A-3) (R*p.val e) 1 hz hu le_rfl
  have h := Table.tested hn hm hp.1 hj hr hb (hp.2.1.trans_eq hp.2.2.1.symm)
    hw' (by rw [he,ha];exact ht')
  have heq : law (P A n) p.val a = law (P A n) p.val b :=
    (win_mono p hp.2.2.1.le).antisymm (win_mono p hp.2.2.1.ge)
  rw [heq,sub_add_cancel] at h
  exact (ordinary_response hp).mp h

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.weak_of_core
