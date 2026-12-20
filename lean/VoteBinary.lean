import VoteMarked
import VoteRay
open Finset Function
noncomputable section
namespace Votes
namespace Binary
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}
variable {a b : A}


theorem all_names (hm : Fintype.card A = 2) (h : a ≠ b) :
    (univ : Finset A) = {a,b} := by
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  simp [hm,h]

omit [DecidableEq A] in
theorem half (hm : Fintype.card A = 2) : u A = 1/2 := by
  norm_num [u,size,hm]

theorem either (hm : Fintype.card A = 2) (h : a ≠ b) (j : A) : j = a ∨ j = b := by
  have hj := mem_univ j
  rwa [all_names hm h,mem_insert,mem_singleton] at hj

theorem pair_sum (hm : Fintype.card A = 2) (h : a ≠ b) (f : A → ℝ) :
    ∑ j, f j = f a + f b := by
  rw [all_names hm h,sum_insert (by simp [h]),sum_singleton]

theorem pair_product (hm : Fintype.card A = 2) (h : a ≠ b) (f : A → ℝ) :
    ∏ j, f j = f a * f b := by
  rw [all_names hm h,prod_insert (by simp [h]),prod_singleton]

theorem pair_counts (hm : Fintype.card A = 2) (h : a ≠ b) (x : Sample A n) :
    count x a + count x b = n := by
  have ht := count_total x
  rw [pair_sum hm h] at ht
  exact_mod_cast ht

variable [Nonempty A]

theorem pair_rule (hm : Fintype.card A = 2) (h : a ≠ b) (x : Sample A n) :
    (plurality x).val a =
      if count x a = count x b then 1/2 else if count x b < count x a then 1 else 0 := by
  split
  next he =>
    have hw : winners x = univ := by
      apply exact_winners x _ (count x a) univ_nonempty
      · intro j _
        rcases either hm h j with rfl|rfl
        · rfl
        · exact he.symm
      · simp
    simp [plurality,hw,hm]
  next he =>
    split
    next hl =>
      have hw : winners x = {a} := by
        apply exact_winners x _ (count x a) (singleton_nonempty _)
        · simp
        intro j hj
        rcases either hm h j with e|e
        · simp [e] at hj
        · rwa [e]
      simp [plurality,hw]
    next hl =>
      have hw : winners x = {b} := by
        apply exact_winners x _ (count x b) (singleton_nonempty _)
        · simp
        intro j hj
        rcases either hm h j with e|e
        · rw [e];omega
        · simp [e] at hj
      simp [plurality,hw,h]

def swing (a b : A) (x : Sample A n) :=
    (plurality (addVote a x)).val a - (plurality (addVote b x)).val a

theorem swing_formula (hm : Fintype.card A = 2) (h : a ≠ b) (x : Sample A n) :
    swing a b x = if count x a = count x b then 1
      else if count x a + 1 = count x b ∨ count x b + 1 = count x a then 1/2 else 0 := by
  rw [swing, pair_rule hm h,pair_rule hm h]
  simp only [count_add,if_neg h,if_neg h.symm,zero_add]
  split_ifs <;> first | omega | norm_num

theorem swing_flip (hm : Fintype.card A = 2) (h : a ≠ b) (x : Sample A n) :
    swing a b (label (Equiv.swap a b) x) = swing a b x := by
  have ha := count_label (Equiv.swap a b) x a
  have hb := count_label (Equiv.swap a b) x b
  rw [Equiv.swap_apply_left] at ha
  rw [Equiv.swap_apply_right] at hb
  rw [swing_formula hm h,swing_formula hm h,ha,hb]
  split_ifs <;> first | rfl | omega

end Binary
end Votes
#print axioms Votes.Binary.swing_formula
