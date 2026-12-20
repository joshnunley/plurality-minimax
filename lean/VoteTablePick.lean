import VoteTableBase

open Finset Function
noncomputable section
namespace Votes.Phase.Table
open Votes.Small Votes.Caps
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {k h l m r : ℕ} {x z y : ℝ}

omit [Nontrivial A] in
theorem pick (hm : 3 ≤ Fintype.card A) (hab : p.val b < p.val a)
    (hl : Pack.second p a b) (hc : (Pack.thin p b).card ≤ 1) :
    ∃ j ∈ rest b a, ∀ i ∈ (rest b a).erase j, p.val i = p.val b ∨ p.val i = 0 := by
  have hne : a ≠ b := fun h => hab.ne (congrArg p.val h.symm)
  have hex : ∃ j ∈ rest b a, ∀ i ∈ Pack.thin p b, i = j := by
    by_cases h : (Pack.thin p b).Nonempty
    · obtain ⟨j,hj⟩ := h
      have hu := (Pack.thin_iff.mp hj).2
      have hja : j ≠ a := fun he => hab.not_ge (he ▸ hu.le)
      exact ⟨j,rest_iff.mpr ⟨hja,fun he => hu.ne (congrArg p.val he)⟩,
        fun i hi => card_le_one.mp hc i hi j hj⟩
    obtain ⟨j,hj⟩ := rest_ne hne hm
    exact ⟨j,hj,fun i hi => (h ⟨i,hi⟩).elim⟩
  obtain ⟨j,hj,h⟩ := hex
  refine ⟨j,hj,fun i hi => ?_⟩
  obtain ⟨hij,hi⟩ := mem_erase.mp hi
  have hi' := hl i (rest_iff.mp hi).1
  by_cases he : p.val i = 0
  · exact Or.inr he
  exact Or.inl (hi'.eq_or_lt.resolve_right (fun ht =>
    hij (h i (Pack.thin_iff.mpr ⟨lt_of_le_of_ne (p.nn i) (Ne.symm he),ht⟩))))

omit [Nontrivial A] in
theorem units_le {w : A → ℝ} {j : A} (hne : a ≠ b) (hj : j ∈ rest b a) :
    units w b a j ≤ Fintype.card A - 3 := by
  unfold units
  apply le_trans (List.length_filter_le _ _)
  rw [length_toList,card_erase_of_mem hj,rest_card hne]
  omega

omit [Nontrivial A] in
theorem units_sum {w : A → ℝ} {j : A}
    (hw : ∀ i ∈ (rest b a).erase j, w i = 1 ∨ w i = 0) :
    ∑ i ∈ (rest b a).erase j, w i = (units w b a j : ℝ) := by
  let S := (rest b a).erase j
  have h : units w b a j = (S.filter (fun i => w i = 1)).card := by
    unfold units
    rw [←List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
    simp [List.toFinset_filter,S]
  rw [h,←sum_boole]
  refine sum_congr rfl fun i hi => ?_
  rcases hw i hi with he|he <;> simp [he]

omit [Nontrivial A] in
theorem sum_eq {w : A → ℝ} {j : A} (hne : a ≠ b) (hj : j ∈ rest b a)
    (hw : ∀ i ∈ (rest b a).erase j, w i = 1 ∨ w i = 0) (hb : w b = 1) :
    w a + 1 + units w b a j + w j = ∑ i, w i := by
  rw [←units_sum hw,←sum_erase_add univ w (mem_univ b),
    ←sum_erase_add _ w (mem_erase.mpr ⟨hne,mem_univ a⟩),hb]
  have hx := sum_erase_add _ w hj
  rw [←show ∑ x ∈ (rest b a).erase j, w x + w j = ∑ x ∈ (univ.erase b).erase a, w x from hx]
  ring

end Votes.Phase.Table
#print axioms Votes.Phase.Table.pick
#print axioms Votes.Phase.Table.sum_eq

