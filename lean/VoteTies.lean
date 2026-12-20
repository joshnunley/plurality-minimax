import VoteMarked

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

theorem win_iff (x : Sample A n) (i : A) :
    i ∈ winners x ↔ ∀ j, count x j ≤ count x i := by
  constructor
  · intro h j
    exact (count_le x j).trans_eq (mem_filter.mp h).2.symm
  · intro h
    exact mem_filter.mpr ⟨mem_univ i, (count_le x i).antisymm (Finset.sup_le fun j _ => h j)⟩

variable [Nonempty A]

theorem winner_pos {x : Sample A n} {i : A} (hi : i ∈ winners x) :
    0 < (plurality x).val i := by
  simp only [plurality, if_pos hi]
  exact inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ⟨i, hi⟩))

theorem loser_zero {x : Sample A n} {i : A} (hi : i ∉ winners x) :
    (plurality x).val i = 0 := by simp only [plurality, if_neg hi]

theorem compare_ties {x y : Sample A n} {i : A} (hi : i ∈ winners x)
    (hj : i ∈ winners y) (π : Equiv.Perm A)
    (h : ∀ j ∈ winners y, π j ∈ winners x) :
    (plurality x).val i ≤ (plurality y).val i := by
  have hs : (winners y).map π.toEmbedding ⊆ winners x := by
    intro j hj'
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hj'
    exact h b hb
  have hc := card_le_card hs
  rw [card_map] at hc
  simp only [plurality, if_pos hi, if_pos hj]
  exact (inv_le_inv₀ (Nat.cast_pos.mpr (card_pos.mpr ⟨i, hi⟩))
    (Nat.cast_pos.mpr (card_pos.mpr ⟨i, hj⟩))).mpr (Nat.cast_le.mpr hc)

/-- Changing a ballot to the comparator cannot lower its tie weight. -/
theorem own_vote (x : Sample A n) (a b : A) :
    (plurality (addVote a x)).val b ≤ (plurality (addVote b x)).val b := by
  by_cases ha : b ∈ winners (addVote a x)
  · have hb : b ∈ winners (addVote b x) := by
      rw [win_iff] at ha ⊢
      intro j
      specialize ha j
      simp only [count_add] at ha ⊢
      split_ifs at * <;> subst_vars <;> omega
    apply compare_ties ha hb (Equiv.refl A)
    intro j hj
    change j ∈ _
    by_cases h : j = b
    · subst j; exact ha
    have he := (win_iff _ _).mp hj b
    apply (win_iff _ _).mpr
    intro k
    apply le_trans ((win_iff _ _).mp ha k)
    simp only [count_add, if_true, if_neg (Ne.symm h)] at he ⊢
    split_ifs <;> omega
  rw [loser_zero ha]
  exact Dist.nn _ _

/-- If the marked ballot goes to a rival with more votes it can only
make winning harder. The map on tied names is the transposition. -/
theorem stronger_rival (x : Sample A n) {a b j : A} (hja : j ≠ a)
    (hjb : j ≠ b) (hc : count x b ≤ count x a) :
    (plurality (addVote a x)).val j ≤ (plurality (addVote b x)).val j := by
  by_cases hj : j ∈ winners (addVote a x)
  · have ha := (win_iff _ _).mp hj a
    simp only [count_add, if_true, if_neg hja.symm] at ha
    have hb : j ∈ winners (addVote b x) := by
      apply (win_iff _ _).mpr
      intro k
      have hk := (win_iff _ _).mp hj k
      simp only [count_add, if_neg hja.symm, if_neg hjb.symm] at hk ⊢
      by_cases h : b = k
      · subst k; rw [if_pos rfl]; omega
      rw [if_neg h]
      split_ifs at hk <;> omega
    apply compare_ties hj hb (Equiv.swap a b)
    intro k hk
    have he := (win_iff _ _).mp hk j
    apply (win_iff _ _).mpr
    intro u
    apply le_trans ((win_iff _ _).mp hj u)
    simp only [count_add, if_neg hjb.symm, if_neg hja.symm] at he ⊢
    by_cases h : k = b
    · subst k; rw [Equiv.swap_apply_right, if_pos rfl]; simp only [if_true] at he; omega
    rw [if_neg (Ne.symm h)] at he
    by_cases h' : k = a
    · subst k; omega
    rw [Equiv.swap_apply_of_ne_of_ne h' h, if_neg (Ne.symm h')]
    exact he
  rw [loser_zero hj]
  exact Dist.nn _ _

end Votes

#print axioms Votes.own_vote
#print axioms Votes.stronger_rival
