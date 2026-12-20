import VotePaired

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

/-- Put the extra pre-existing vote, if any, at a. A marked ballot
for b now raises b's tie weight strictly. -/
theorem close_race (n : ℕ) (p : Dist A) {a b : A} (hb : 0 < p.val b) (ha : p.val b < p.val a) :
    ∃ x : Sample A n, 0 < mass p.val x ∧ count x b ≤ count x a ∧
      count x a ≤ count x b + 1 ∧ ∀ j, count x j ≤ count x a := by
  have hba : b ≠ a := fun h => ha.ne (congrArg p.val h)
  let k := (n + 1) / 2
  let x : Sample A n := fun l => if l.val < k then a else b
  have hm : 0 < mass p.val x := by
    apply prod_pos
    intro l _
    unfold x
    split
    · exact hb.trans ha
    · exact hb
  have hx : count x a = k := by
    have he : ({l | x l = a} : Finset (Fin n)) = ({l : Fin n | l.val < k} : Finset (Fin n)) := by
      ext l; simp [x, hba]
    rw [count, he, Fin.card_filter_val_lt, min_eq_right (by unfold k; omega)]
  have hy : count x a + count x b = n := by
    have he : ({l | x l = b} : Finset (Fin n)) = ({l | ¬ x l = a} : Finset (Fin n)) := by
      ext l
      simp only [mem_filter, x]
      split <;> simp [hba, hba.symm]
    rw [count, count, he, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hl : count x b ≤ count x a := by unfold k at hx; omega
  refine ⟨x, hm, hl, by unfold k at hx; omega, ?_⟩
  intro j
  by_cases h : a = j
  · subst j; exact le_rfl
  by_cases h' : b = j
  · subst j; exact hl
  have hj : count x j = 0 := by
    rw [count, card_eq_zero]
    ext l
    simp only [mem_filter, notMem_empty, x]
    split <;> simp [h,h']
  rw [hj]
  exact Nat.zero_le _

variable [Nonempty A]

theorem added_strict (p : Dist A) {a b : A} (hb : 0 < p.val b) (ha : p.val b < p.val a) :
    added p n a b < added p n b b := by
  obtain ⟨x, hx, h₁, h₂, htop⟩ := close_race n p hb ha
  have hba : b ≠ a := fun h => ha.ne (congrArg p.val h)
  have hw : b ∈ winners (addVote b x) := by
    apply (win_iff _ _).mpr
    intro j
    rw [count_add, count_add, if_pos rfl]
    by_cases h : b = j
    · subst j; simp
    rw [if_neg h]
    have := htop j
    omega
  have hl : b ∉ winners (addVote a x) := by
    intro h
    have hs := (win_iff _ _).mp h a
    simp only [count_add, if_true, if_neg hba.symm] at hs
    omega
  have he : (plurality (addVote a x)).val b < (plurality (addVote b x)).val b := by
    rw [loser_zero hl]; exact winner_pos hw
  exact sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (own_vote y a b) (mass_nn p y))
    ⟨x, mem_univ x, mul_lt_mul_of_pos_left he hx⟩

theorem transfers (hn : 0 < n) :
    TransferSigns (plurality (A := A) (n := n)) := by
  cases n with
  | zero => omega
  | succ k =>
    constructor
    · intro p a b hp j hj
      rw [derivative_move]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (added_mono p hp hj))
    · intro p a b hp h
      rw [derivative_move]
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (added_strict p hp h))

end Votes

#print axioms Votes.added_strict
#print axioms Votes.transfers
