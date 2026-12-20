import VoteColumns
import VoteTieBound
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

variable {i a j : A} {x : Sample A n} {p : Dist A}

omit [Nontrivial A] in
theorem runner_gap (p : Dist A) (h : p.val i ≤ p.val a)
    (hx : count x i = count x a + 1) : p.val a ≤ gapWeight p i a x := by
  rw [gapWeight,hx,Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (count x a))]

theorem front_nn (p : Dist A) (hia : i ≠ a) (h : p.val i ≤ p.val a) (x : Sample A n) :
    0 ≤ front p i a x := by
  by_cases e : harm x a i = 0
  · simp [front,e]
  have hg : 0 ≤ gapWeight p i a x := sub_nonneg.mpr
    (mul_le_mul h (Nat.cast_le.mpr (harm_support x hia e).1)
      (Nat.cast_nonneg _) (p.nn _))
  exact mul_nonneg (mul_nonneg (p.nn _) hg) (sub_nonneg.mpr (other_vote x hia))

theorem double_front (p : Dist A) (hia : i ≠ a) (h : p.val i ≤ p.val a) (x : Sample A n) :
    0 ≤ column p i a a x + column p i a i x := by
  have hf := front_nn p hia h x
  unfold column
  rw [←mul_add]
  apply mul_nonneg (mass_nn p _)
  by_cases he : count x i = count x a + 1
  · have hg := runner_gap p h he
    have hv : 0 ≤ (p.val a+p.val i) * (gapWeight p i a x-p.val a) :=
      mul_nonneg (add_nonneg (p.nn _) (p.nn _)) (sub_nonneg.mpr hg)
    have hh : 0 ≤ harm x a i := sub_nonneg.mpr (other_vote x hia)
    rw [correction,if_pos he,if_pos rfl,show correction p i a i x = 0 by simp [correction],front]
    linarith only [mul_nonneg hv hh]
  simpa [correction,he] using add_nonneg hf hf

omit [Nontrivial A] in
theorem loss_cost {a b c w : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hc : b ≤ c) (hw : a-b ≤ w) :
    -(b * c) ≤ 2*(b*w) + ((c-b)*w-c*a) := by
  linarith only [mul_le_mul_of_nonneg_left hw (add_nonneg hb (hb.trans hc)),
    mul_nonneg hb (sub_nonneg.mpr hba)]

theorem tied_credit (p : Dist A) (hia : i ≠ a) (hji : j ≠ i) (haj : a ≠ j)
    (h : p.val i ≤ p.val j) (h' : p.val j ≤ p.val a)
    (hj : count x i = count x j + 1) (ha : count x a = count x i) :
    -(p.val i * p.val j) * harm x j i ≤ front p i a x + correction p i a j x := by
  have hw : p.val a - p.val i ≤ gapWeight p i a x := by
    rw [gapWeight,ha,hj,Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right (h.trans h') (Nat.cast_nonneg (α:=ℝ) (count x j))]
  have hv := loss_cost (p.nn i) (h.trans h') h hw
  have h₂ := mul_le_mul_of_nonneg_left (twice hia.symm hji ha hj)
    (mul_nonneg (p.nn i) ((sub_nonneg.mpr (h.trans h')).trans hw))
  have hh : 0 ≤ harm x j i := sub_nonneg.mpr (other_vote x hji.symm)
  rw [front,correction,if_pos hj,if_neg haj,add_zero]
  linarith only [h₂,mul_le_mul_of_nonneg_right hv hh]

theorem low_credit (p : Dist A) (hji : j ≠ i) (haj : a ≠ j)
    (h : p.val i ≤ p.val j) (h' : p.val j ≤ p.val a)
    (hj : count x i = count x j + 1) (ha : count x a ≤ count x j) :
    -(p.val i * p.val a) * harm x j i ≤ correction p i a j x := by
  have hw : p.val a ≤ gapWeight p i a x := by
    rw [gapWeight,hj,Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul (h.trans h') (Nat.cast_le.mpr ha : (count x a:ℝ) ≤ count x j)
      (Nat.cast_nonneg _) (p.nn a)]
  rw [correction,if_pos hj,if_neg haj,add_zero]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (other_vote x hji.symm))
  linarith only [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr h)]

end Votes.Phase
#print axioms Votes.Phase.tied_credit
#print axioms Votes.Phase.double_front
