import VotePrefixDeletion

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def ShortProblem (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ (W : Finset A) (a b e : A), a ∈ W → b ∈ W → e ∈ W → a ≠ b → e ≠ a → e ≠ b →
    ∀ (l t : ℕ), n = l+t → 5 ≤ l → t^2 < l → ∀ h : ℕ,
      2*h ≤ l → PrefixEntry W a b e n l t h

theorem total_from_short (hh : ShortProblem A n) {W : Finset A} (ha : a ∈ W)
    (hb : b ∈ W) (hab : a ≠ b) (he : n = l+t) (hl : 5 ≤ l) (ht : t^2 < l) (e : A) :
    0 ≤ ∑ z : Sample A l × A, mass (mask W) z.1 * mask W z.2 *
      chargeWord a b n t z.1 z.2 := by
  by_cases hw : W=univ
  · subst W
    have hf : Fits (uniform A) univ b e 1 := by
      intro i
      simp [uniform,mask]
    have hp : Profile (uniform A) a b := by
      refine ⟨hab,u_pos _,rfl,fun _ => le_rfl,?_⟩
      have hne : Pack.thin (uniform A) b = ∅ :=
        eq_empty_of_forall_notMem fun i hi => (Pack.thin_iff.mp hi).2.ne rfl
      simp [hne]
    exact end_total hf hp (enough_from_check hp (check_uniform (by omega) hab) he)
  have hxo : ∃ i : A, i ∉ W := by
    by_contra! h
    exact hw (eq_univ_of_forall h)
  obtain ⟨i,hi⟩ := hxo
  exact (deletion W i hi a b n l t).mp
    (hh (insert i W) a b i (mem_insert_of_mem ha) (mem_insert_of_mem hb)
      (mem_insert_self _ _) hab (fun h => hi (h ▸ ha)) (fun h => hi (h ▸ hb))
      l t he hl ht 0 (by simp))

theorem short_suffices (hh : ShortProblem A n) : PrefixProblem A n := by
  intro W a b e ha hb hw hab he hne l t hn hl ht h _
  by_cases hu : 2*h ≤ l
  · exact hh W a b e ha hb hw hab he hne l t hn hl ht h hu
  exact high_prefix hab hne (total_from_short hh ha hb hab hn hl ht e) (lt_of_not_ge hu)

theorem cutoff_from_short (hn : 9 ≤ n)
    (hc : 3 ≤ Fintype.card A → 9 ≤ n → ShortProblem A n) : Conclusion A n :=
  cutoff_from_prefix (by omega) (fun hm hv => short_suffices (hc hm hv))

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.short_suffices
#print axioms Votes.Phase.Sparse.cutoff_from_short

