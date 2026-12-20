import VotePaired

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

variable [Nonempty A]

theorem other_vote (x : Sample A n) {a j : A} (hj : j ≠ a) :
    (plurality (addVote a x)).val j ≤ (plurality x).val j := by
  by_cases h : j ∈ winners (addVote a x)
  · have ho : j ∈ winners x := by
      apply (win_iff _ _).mpr
      intro k
      have he := (win_iff _ _).mp h k
      simp only [count_add, if_neg hj.symm] at he
      omega
    have hs : winners x ⊆ winners (addVote a x) := by
      intro k hk
      apply (win_iff _ _).mpr
      intro l
      apply le_trans ((win_iff _ _).mp h l)
      have he := (win_iff _ _).mp hk j
      simp only [count_add, if_neg hj.symm]
      omega
    simp only [plurality, if_pos ho, if_pos h]
    exact (inv_le_inv₀ (Nat.cast_pos.mpr (card_pos.mpr ⟨j,h⟩))
      (Nat.cast_pos.mpr (card_pos.mpr ⟨j,ho⟩))).mpr (Nat.cast_le.mpr (card_le_card hs))
  rw [loser_zero h]
  exact Dist.nn _ _

/-- The expected loss of probability at j caused by adding a vote for a.
For distinct names, using the same random priority, this is exactly the
probability of changing the winner from j to a. The signed diagonal is
the negative of the probability gain. -/
def pivot (p : Dist A) (n : ℕ) (a j : A) :=
  law (plurality (n := n)) p.val j - added p n a j

theorem pivot_total (p : Dist A) (i : A) : ∑ j, pivot p n i j = 0 := by
  unfold pivot
  rw [sum_sub_distrib, sum_law _ _ p.total]
  unfold added
  rw [sum_comm]
  simp_rw [← mul_sum, Dist.total, mul_one]
  rw [sum_mass _ p.total, sub_self]

theorem pivot_change (p : Dist A) (a b j : A) :
    change (plurality (n := n + 1)) p (move a b) j =
      (n+1 : ℝ) * (pivot p n b j - pivot p n a j) := by
  rw [derivative_move]
  unfold pivot
  ring

def harm (x : Sample A n) (i j : A) :=
  (plurality x).val j - (plurality (addVote i x)).val j

theorem harm_label (π : Equiv.Perm A) (x : Sample A n) (i j : A) :
    harm (label π x) (π i) (π j) = harm x i j := by
  rw [harm, ← label_add, plurality_label, plurality_label, harm]

theorem harm_order (x : Sample A n) {i a : A} (hia : i ≠ a)
    (hc : count x i ≤ count x a) : harm x a i ≤ harm x i a := by
  have hn : i ∉ winners (addVote a x) := by
    intro h
    have hx := (win_iff _ _).mp h a
    simp only [count_add, if_neg hia.symm, if_true] at hx
    omega
  rw [harm, harm, loser_zero hn, sub_zero]
  by_cases hi : i ∈ winners x
  · have ha : a ∈ winners x :=
      (win_iff _ _).mpr fun j => ((win_iff _ _).mp hi j).trans hc
    have hq : a ∉ winners (addVote i x) := by
      intro h
      have hx := (win_iff _ _).mp h i
      have hy := (win_iff _ _).mp hi a
      simp only [count_add, if_neg hia, if_true] at hx
      omega
    rw [loser_zero hq, sub_zero]
    simp only [plurality, if_pos hi, if_pos ha, le_refl]
  rw [loser_zero hi]
  exact sub_nonneg.mpr (other_vote x hia.symm)

theorem pivot_order (p : Dist A) {i a : A} (hia : i ≠ a) (hp : p.val i ≤ p.val a) :
    pivot p n a i ≤ pivot p n i a := by
  have hs (r s : A) : pivot p n r s = ∑ x : Sample A n, mass p.val x * harm x r s := by
    simp only [pivot, law, added, harm, mul_sub, sum_sub_distrib]
  rw [hs, hs, ← sub_nonneg, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply pair_comparison p hp
  · intro x
    have ha := harm_label (Equiv.swap a i) x a i
    have hi := harm_label (Equiv.swap a i) x i a
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at ha hi
    rw [ha, hi, neg_sub]
  · exact fun x hx => sub_nonneg.mpr (harm_order x hia hx)

end Votes

#print axioms Votes.pivot_total
#print axioms Votes.pivot_order
