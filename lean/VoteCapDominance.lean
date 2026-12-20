import VoteCapFar

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [Nontrivial A] in
theorem far_positive {h : ℕ} (hl : l ≤ Fintype.card A*(h+1)) (i : A) (x : Sample A l) :
    0 ≤ farPay i h x := by
  unfold farPay
  split
  next hh =>
    apply sub_nonneg.mpr
    unfold size
    exact_mod_cast hl.trans (Nat.mul_le_mul_left _ hh)
  exact le_rfl

omit [Nontrivial A] in
theorem far_control (e : A) [Nontrivial (others e)] {h : ℕ}
    (hl : l ≤ Fintype.card (others e)*(h+1)) (x : Sample (others e) l) :
    (size (others e)*peak x - l) * (1-winExtra e (h+1) x) ≤
      ∑ i, farPay i h x := by
  by_cases hh : h < peak x
  · obtain ⟨i,hi⟩ := has_winner x
    have hm := (mem_filter.mp hi).2
    have hp := far_positive hl i x
    rw [farPay,hm,if_pos hh] at hp
    apply le_trans _ (single_le_sum (f:=fun j => farPay j h x)
      (fun j _ => far_positive hl j x) (mem_univ i))
    rw [farPay,hm,if_pos hh]
    exact mul_le_of_le_one_right hp (sub_le_self _ (extra_nonneg _ _ _))
  rw [extra_full e (show peak x < h+1 by omega),sub_self,mul_zero]
  exact sum_nonneg fun j _ => far_positive hl _ _

theorem far_block (e : A) [Nontrivial (others e)] (i : others e) {h : ℕ}
    (hl : l ≤ Fintype.card (others e)*(h+1))
    (hf : (↑(l+(h+1)):ℝ) * cutoff A (l+(h+1)) * countAtom i (l-1) h ≤ 1) :
    (∑ y : Sample (others e) l, netAt e (l+(h+1)) (joinCounts e (h+1) y)) ≤ 0 := by
  have hp : 0 ≤ (↑(l+(h+1)):ℝ) * cutoff A (l+(h+1)) :=
    mul_nonneg (Nat.cast_nonneg _) (cutoff_pos (by omega)).le
  have hz := sum_le_sum (s:=univ) (fun y _ => far_control e hl y)
  rw [far_sum i] at hz
  have hk : 1 ≤ size (others e) := by
    unfold size
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hc : (Fintype.card (Sample (others e) l):ℝ) = size (others e) ^ l := by
    simp [Sample,size]
  simp_rw [slice_split]
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,hc,
    show size A - 2 = size (others e)-1 by rw [size_others];ring]
  linarith only [mul_le_mul_of_nonneg_left hz hp,mul_le_mul_of_nonneg_left hf
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) (sub_nonneg.mpr hk))
      (pow_nonneg (size_pos (others e)).le l))]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.far_control
#print axioms Votes.Phase.Sparse.far_block

