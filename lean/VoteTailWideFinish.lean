import VoteTailSparsePair

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

/-- The remaining numerical bound on the mean winning margin for
fields with at least 33 names. -/
def wideParameter (m n : ℕ) : ℝ :=
  if m ≤ n then 17/10 else if m ≤ 4*n then 37/20 else 14/5

theorem wide_field_tests (hm : 33 ≤ Fintype.card A) (hn : 83 ≤ n)
    (hd : Adjacent A n) (hg : MarginBound A n (wideParameter (Fintype.card A) n)) :
    FieldTests A n := by
  let r := wideParameter (Fintype.card A) n
  have hr : 0 ≤ r := by unfold r wideParameter;split_ifs <;> norm_num
  refine ⟨hd,r,hr,hg,?_⟩
  intro e _ h hl hh
  rcases le_or_gt (Fintype.card A) n with hk|hk
  · exact dense_wide_test e hm hn hk (by omega) hl (by simp [r,wideParameter,hk])
  have h₀ : r ≤ 14/5 := by unfold r wideParameter;split_ifs <;> norm_num
  have hx (h : Fintype.card A ≤ 4*n) : r ≤ 37/20 := by
    simp [r,wideParameter,h,hk.not_ge]
  by_cases hu : 2 ≤ h
  · exact sparse_high_test e hn hk.le hu (by omega) hl h₀ hx
  have ht : h ≠ 0 := by intro he;rw [he,Nat.mul_zero] at hl;omega
  rw [show h=1 by omega]
  exact sparse_pair_test e hn hk h₀ hx

theorem cutoff_from_wide_field (hn : 92 ≤ n)
    (hw : ∀ l t : ℕ, n=l+t → t^2 < l →
      ∀ (B : Type) [Fintype B] [DecidableEq B] [Nontrivial B],
        33 ≤ Fintype.card B → Fintype.card B ≤ Fintype.card A →
        Adjacent B l ∧ MarginBound B l (wideParameter (Fintype.card B) l))
    (hs : ∀ l t : ℕ, n=l+t → t^2 < l →
      ∀ (B : Type) [Fintype B] [DecidableEq B] [Nontrivial B],
        3 ≤ Fintype.card B → Fintype.card B ≤ 32 → Fintype.card B ≤ Fintype.card A →
        CountTest B l) :
    Conclusion A n := by
  apply cutoff_from_counts hn
  intro l t he ht B _ _ _ hm hu
  have h₀ := t_small he hn ht
  by_cases hb : Fintype.card B ≤ 32
  · exact hs l t he ht B hm hb hu
  have hf : 33 ≤ Fintype.card B := by omega
  obtain ⟨hd,hg⟩ := hw l t he ht B hf hu
  obtain ⟨_,α,hr,hα,hv⟩ := wide_field_tests hf h₀ hd hg
  apply count_region (by omega) hm hd
  intro e h hl hh
  have : Nontrivial (others e) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_others];omega)
  rcases hv e h hl hh with hx|hx
  · exact compare_suffices e (by omega) (by omega)
      (tail_from_tests e (by omega) (by omega) hl hr hα hx)
  exact far_tail e hl hx

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.wide_field_tests
#print axioms Votes.Phase.Sparse.cutoff_from_wide_field

