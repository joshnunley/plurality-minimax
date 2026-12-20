import VotePairExponent

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


theorem half_no_pair (W : Finset A) (hn : 83 ≤ n)
    (hm : 2*n ≤ Fintype.card A) (hu : Fintype.card A ≤ 4*n)
    (hw : Fintype.card A / 2 ≤ W.card) :
    capProb (uniform A) W n 1 ≤ 9/400 := by
  obtain ⟨e⟩ := (inferInstance : Nonempty A)
  have h₁ : (2:ℝ)*n ≤ size A := by unfold size;exact_mod_cast hm
  have h₂ : size A ≤ 4*(n:ℝ) := by unfold size;exact_mod_cast hu
  have h₃ : (62:ℝ)*size A ≤ 125*W.card := by
    unfold size
    exact_mod_cast (show 62*Fintype.card A ≤ 125*W.card by omega)
  have h₄ := u_pos A
  have h₅ := two_mass_lower e hn
    (by linarith only [mul_le_mul_of_nonneg_right h₂ h₄.le,size_u A])
    (by linarith only [mul_le_mul_of_nonneg_right h₁ h₄.le,size_u A])
  apply le_trans (caps_le e n 1 W)
  obtain ⟨ha,hb⟩ := count_tail_unit e n 1
  exact half_exp (by linarith only [h₅,mul_le_mul_of_nonneg_right h₃ ha]) hb

theorem second_from_pairs (x : Sample A n) (W : Finset A) :
    2 ≤ (peak x:ℝ) - topGap x + (2 * capValue W 1 (count x) +
      2 * capValue Wᶜ 1 (count x)) := by
  obtain ⟨i,hi⟩ := has_winner x
  rw [gap_at_first x (mem_filter.mp hi).2,sub_sub_cancel]
  have h (S : Finset A) (hs : i ∉ S) :
      (2:ℝ) ≤ oppMax i (count x) + 2 * capValue S 1 (count x) := by
    have hh : S.sup (count x) ≤ oppMax i (count x) :=
      Finset.sup_le fun j hj => le_sup (mem_erase.mpr ⟨fun he => hs (he ▸ hj),mem_univ _⟩)
    unfold capValue
    split
    · linarith only [Nat.cast_nonneg (α:=ℝ) (oppMax i (count x))]
    rw [mul_zero,add_zero]
    exact_mod_cast (show 2 ≤ oppMax i (count x) by omega)
  have hp (S : Finset A) : 0 ≤ capValue S 1 (count x) := by
    unfold capValue;split <;> norm_num
  by_cases he : i ∈ W
  · linarith only [h _ (notMem_compl.mpr he),hp W]
  linarith only [h W he,hp Wᶜ]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.half_no_pair
#print axioms Votes.Phase.Sparse.second_from_pairs

