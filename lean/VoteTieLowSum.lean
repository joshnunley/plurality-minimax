import VoteTieLow

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem low_slice_exact (e : A) [Nontrivial (others e)] {s : ℕ}
    (hs : size (others e) * s ≤ l) (hl : 0 < l) :
    (∑ x : Sample A (l+s), if count x e = s then netPrize e x else 0) =
    ((l+s).choose s:ℝ) *
      (((↑(l+s):ℝ)*cutoff A (l+s) - l*cutoff (others e) l) *
        ∑ y : Sample (others e) l, (size (others e) * peak y - l)) := by
  rw [net_slice]
  congr 1
  simp_rw [low_prize e hs]
  rw [sum_sub_distrib,←mul_sum,←sum_mul,←uniform_excess _ hl]
  ring

theorem low_slice (e : A) [Nontrivial (others e)] {s : ℕ}
    (hn : 0 < n) (hs : Fintype.card A * s ≤ n)
    (hd : cutoff (others e) n ≤ cutoff A n) :
    0 ≤ ∑ x : Sample A n, if count x e = s then netPrize e x else 0 := by
  have h₂ : 2 ≤ Fintype.card A :=
    Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial A)
  have h₁ : 2*s ≤ n := (Nat.mul_le_mul_right s h₂).trans hs
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show s ≤ n by omega)
  have hl : 0 < l := by omega
  have hk : size (others e)*s ≤ l := by
    rw [size_others,sub_mul,one_mul,sub_le_iff_le_add]
    unfold size
    exact_mod_cast hs
  rw [low_slice_exact e hk hl]
  have hw : 0 ≤ (↑(l+s):ℝ)*cutoff A (l+s) - l*cutoff (others e) l :=
    sub_nonneg.mpr ((cutoff_subsample (others e) hl (Nat.le_add_right l s)).trans
      (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)))
  refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hw ?_)
  refine sum_nonneg fun y _ => sub_nonneg.mpr ?_
  have h := mul_le_mul_of_nonneg_left (mean_le_peak y) (size_pos (others e)).le
  rw [mul_left_comm,size_u,mul_one] at h
  exact h

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.low_slice_exact
#print axioms Votes.Phase.Sparse.low_slice

