import VotePrefixTest

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [Nontrivial A] in
theorem weak_choice (hp : Profile p a b) (hm : 3 ≤ Fintype.card A) :
    ∃ e : A, e ≠ a ∧ e ≠ b ∧ ∀ j ∈ Pack.thin p b, j=e := by
  rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp hp.2.2.2.2) with hz|hz
  · have h : ∃ e : A, e ≠ a ∧ e ≠ b := by
      by_contra! h
      have he : univ ⊆ ({a,b} : Finset A) := by
        intro j _
        by_cases hj : j = a
        · simp [hj]
        simp [h j hj]
      have h' := card_le_card he
      rw [card_univ,card_insert_of_notMem (by simp [hp.1]),card_singleton] at h'
      omega
    obtain ⟨e,ha,hb⟩ := h
    exact ⟨e,ha,hb,by simp [card_eq_zero.mp hz]⟩
  obtain ⟨e,he⟩ := card_eq_one.mp hz
  have hh : e ∈ Pack.thin p b := by simp [he]
  have hl := (Pack.thin_iff.mp hh).2
  exact ⟨e,fun h => hl.ne ((congrArg p.val h).trans hp.2.2.1),
    fun h => hl.ne (congrArg p.val h),by simp [he]⟩

omit [Nontrivial A] in
theorem fit_mask (hp : Profile p a b) (hm : 3 ≤ Fintype.card A) :
    ∃ (W : Finset A) (e : A) (z : ℝ), a ∈ W ∧ b ∈ W ∧ e ∈ W ∧ e ≠ a ∧ e ≠ b ∧
      0 ≤ z ∧ z ≤ 1 ∧ Fits p W b e z := by
  obtain ⟨e,ha,hb,he⟩ := weak_choice hp hm
  let W := insert e (regulars p b)
  have hw : ∀ j : A, j ∈ W ↔ j=e ∨ p.val j=p.val b := by simp [W,regulars]
  refine ⟨W,e,p.val e/p.val b,(hw a).mpr (Or.inr hp.2.2.1),
    (hw b).mpr (Or.inr rfl),(hw e).mpr (Or.inl rfl),ha,hb,
    div_nonneg (p.nn e) hp.2.1.le,(div_le_one hp.2.1).mpr (hp.2.2.2.1 e),?_⟩
  intro j
  by_cases h : j=e
  · subst j
    simp [bonusIndex,mask,W,mul_div_cancel₀ _ hp.2.1.ne']
  rw [bonusIndex,if_neg h,pow_zero,mul_one,mask]
  split
  next hj => rw [mul_one];exact ((hw j).mp hj).resolve_left h
  next hj =>
    rw [mul_zero]
    rcases (p.nn j).eq_or_lt with h₀|h₀
    · exact h₀.symm
    rcases (hp.2.2.2.1 j).eq_or_lt with hl|hl
    · exact (hj ((hw j).mpr (Or.inr hl))).elim
    exact (h (he j (Pack.thin_iff.mpr ⟨h₀,hl⟩))).elim

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.fit_mask

