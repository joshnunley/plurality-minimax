import VoteWideDouble

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem flow_point (p : Dist A) (hne : b ≠ a) (h : p.val b ≤ p.val a)
    (x : Sample A n) :
    (p.val a-p.val b) * (mass p.val x *
      ((count x a:ℝ) * ((count x b:ℝ)*(2-(peak x:ℝ))))) ≤
    n * (p.val a * (mass p.val x * harm x a b) -
      p.val b * (mass p.val (label (Equiv.swap a b) x) * harm x a b)) := by
  let y := label (Equiv.swap a b) x
  have hp := mass_nn p x
  have hv := sub_nonneg.mpr h
  have hh : 0 ≤ harm x a b := sub_nonneg.mpr (other_vote _ hne)
  have hn : 0 ≤ p.val a * (mass p.val x * harm x a b) -
      p.val b * (mass p.val y * harm x a b) := by
    rw [sub_nonneg,←mul_assoc,←mul_assoc]
    by_cases hz : harm x a b = 0
    · simp [hz]
    apply mul_le_mul_of_nonneg_right _ hh
    obtain ⟨h₁,h₂⟩ := harm_support x hne hz
    rcases h₁.eq_or_lt with he|he
    · exact mul_le_mul h (exchange p x he.ge h) (mass_nn p _) (p.nn _)
    exact (one_exchange p x hne (by omega)).le
  have hz := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hn
  by_cases hm : 2 ≤ peak x
  · have hm' : (2:ℝ) ≤ peak x := by exact_mod_cast hm
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hv
      (mul_nonpos_of_nonneg_of_nonpos hp (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hm'))))) hz
  by_cases ha : count x a = 0
  · simpa only [ha,Nat.cast_zero,zero_mul,mul_zero] using hz
  by_cases hb : count x b = 0
  · simpa only [hb,Nat.cast_zero,zero_mul,mul_zero] using hz
  have ha' := count_le x a
  have hb' := count_le x b
  have he : peak x = 1 := by omega
  have h₁ : count x a = 1 := by omega
  have h₂ : count x b = 1 := by omega
  have hm' : mass p.val y ≤ mass p.val x := exchange p x (by omega) h
  have hu : harm x a b = (n:ℝ)⁻¹ := by
    rw [harm,tied_win he h₂,singleton_winner _ _ (repeated he h₁)]
    simp [pure,hne.symm]
  have hn' : 0 < n := by
    have : count x a ≤ n := (card_filter_le _ _).trans_eq (by simp)
    omega
  have hc := mul_inv_cancel₀ (Nat.cast_pos.mpr hn' : (0:ℝ) < n).ne'
  change _ ≤ n * (_ - p.val b * (mass p.val y * _))
  rw [he,h₁,h₂,hu]
  norm_num
  linarith only [mul_le_mul_of_nonneg_left hm' (p.nn b),
    congrArg (fun z : ℝ => p.val a * mass p.val x * z) hc,
    congrArg (fun z : ℝ => p.val b * mass p.val y * z) hc]

theorem flow_avg (p : Dist A) (hne : b ≠ a) (h : p.val b ≤ p.val a) (n : ℕ) :
    (p.val a-p.val b) * avg p (fun x : Sample A n =>
      (count x a:ℝ) * ((count x b:ℝ)*(2-(peak x:ℝ)))) ≤
    n * (p.val a * pivot p n a b - p.val b * pivot p n b a) := by
  have hl (i j : A) : pivot p n i j = ∑ x : Sample A n, mass p.val x * harm x i j := by
    simp only [pivot,law,added,harm,mul_sub,sum_sub_distrib]
  rw [avg,hl,hl,←Equiv.sum_comp (label (Equiv.swap a b))
    (fun x : Sample A n => mass p.val x * harm x b a)]
  rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hf : harm (label (Equiv.swap a b) x) b a = harm x a b := by
    simpa only [Equiv.swap_apply_left,Equiv.swap_apply_right] using harm_label (Equiv.swap a b) x a b
  rw [hf]
  exact flow_point p hne h x

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.flow_avg

