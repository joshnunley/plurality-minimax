import VoteBridgeFar
import VoteBridgeMiddle

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

/-- Inputs to §14 from tail_interface.py. All have bounded integer ranges. -/
structure SmallChecks (m : ℕ) : Prop where
  middle : EndpointChecks m
  ratio : FiveChecks m
  short : ∀ n, 101 ≤ n → n < 1024 → ShortChecks m n

theorem small_field_tests (hn : 101 ≤ n) (hm : 3 ≤ Fintype.card A)
    (hc : SmallChecks (Fintype.card A)) (hd : Adjacent A n)
    (hg : MarginBound A n (alphaSmall (Fintype.card A))) : FieldTests A n := by
  refine ⟨hd,_,?_,hg,?_⟩
  · unfold alphaSmall;split_ifs <;> norm_num
  intro e _ h hl hh
  rcases le_total (size A*countTail e n h) 1 with hp|hp
  · by_cases ht : n < 1024
    · exact short_tail e hn hl hh hp (hc.short n hn ht)
    rcases le_total (↑(h+1):ℝ) ((1/size A+3/50)*n) with hx|hx
    · exact Or.inl (Or.inl ⟨hp,five_ratio e (by omega) hh hx hc.ratio⟩)
    obtain ⟨i⟩ := (inferInstance : Nonempty (others e))
    refine Or.inr ⟨i,fun s hs hv => ?_⟩
    have hs' := hx.trans (Nat.cast_le.mpr hs)
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (Nat.cast_nonneg _) (cutoff_le_one (by omega))) (count_atom_nn i _ _)).trans
      (distant_atom e i hm (by omega) hv hs')
  exact Or.inl (middle_tail e hn hm hl hh hp hc.middle)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.small_field_tests
