import VoteDiluteFinish

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


/-- Fields larger than four times the remaining sample size no longer
enter the hypotheses. All smaller subfields must still be checked,
even if the original field is large. -/
theorem cutoff_from_bounded_fields (hn : 92 ≤ n)
    (hw : ∀ l t : ℕ, n=l+t → t^2 < l →
      ∀ (B : Type) [Fintype B] [DecidableEq B] [Nontrivial B],
        33 ≤ Fintype.card B → Fintype.card B ≤ 4*l → Fintype.card B ≤ Fintype.card A →
        Adjacent B l ∧ MarginBound B l (if Fintype.card B ≤ l then 17/10 else 37/20))
    (hs : ∀ l t : ℕ, n=l+t → t^2 < l →
      ∀ (B : Type) [Fintype B] [DecidableEq B] [Nontrivial B],
        3 ≤ Fintype.card B → Fintype.card B ≤ 32 → Fintype.card B ≤ Fintype.card A →
        CountTest B l) :
    Conclusion A n := by
  apply cutoff_from_wide_field hn _ hs
  intro l t he ht B _ _ _ hm hu
  have h₀ := t_small he hn ht
  by_cases hb : Fintype.card B ≤ 4*l
  · simpa only [wideParameter,if_pos hb] using hw l t he ht B hm hb hu
  rw [wideParameter,if_neg (by omega),if_neg hb]
  exact ⟨adjacent_sparse B (by omega) (by omega),margin_sparse B (by omega) (by omega)⟩

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.cutoff_from_bounded_fields

