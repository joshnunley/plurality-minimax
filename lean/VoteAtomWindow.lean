import VoteAtomWide

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [Nontrivial A] [DecidableEq A] in
theorem many_regulars (hp : Profile p a b) (h : 9 ≤ (regulars p b).card) :
    p.val a ≤ 1/9 := by
  have he : ∑ i ∈ regulars p b, p.val i = (regulars p b).card * p.val b := by
    rw [sum_congr rfl (fun i (hi : i ∈ regulars p b) =>
      show p.val i = p.val b from (mem_filter.mp hi).2),sum_const,nsmul_eq_mul]
  have hs := sum_le_sum_of_subset_of_nonneg (subset_univ (regulars p b))
    (f:=p.val) (fun i _ _ => p.nn i)
  rw [he,p.total] at hs
  have hv : (9:ℝ) ≤ (regulars p b).card := by exact_mod_cast h
  rw [hp.2.2.1]
  linarith only [hs,mul_le_mul_of_nonneg_right hv hp.2.1.le]

theorem narrow_or_paid (hp : Profile p a b) (hn : n = l+t)
    (hw : Window p b n l t) (ht : 1 ≤ cutoff A l * change (P A l) p (move b a) b) :
    (n ≤ 70 ∨ (regulars p b).card ≤ 8 ∧ 1/9 < p.val a) ∨ Enough p a b n l t := by
  by_cases h : n ≤ 70
  · exact Or.inl (Or.inl h)
  have hl : 64 ≤ l := by
    by_contra! he
    have hh := hw.2.2.1
    have hs : t < 8 := by
      by_contra! hg
      have h₀ := Nat.pow_le_pow_left hg 2
      omega
    omega
  rcases le_or_gt (p.val a) (1/9) with hs|hs
  · exact Or.inr (forced_wide hp hl (by omega) hs ht t)
  exact Or.inl (Or.inr ⟨by
    have := mt (many_regulars hp) hs.not_ge
    omega,hs⟩)

theorem cutoff_from_narrow (hn : 9 ≤ n)
    (ht : 3 ≤ Fintype.card A → 9 ≤ n → ∀ (p : Dist A) (a b : A), Profile p a b →
      NeedTie p a b n ∧
      (¬Budget p b n → (n ≤ 70 ∨ (regulars p b).card ≤ 8 ∧ 1/9 < p.val a) →
        Exception p a b n)) : Conclusion A n := by
  apply cutoff_from_ties (by omega)
  intro hm hv p a b hp
  obtain ⟨hd,hc⟩ := ht hm hv p a b hp
  refine ⟨hd,fun hb l t he hl hw => ?_⟩
  exact (narrow_or_paid hp he hw (hd l t he hl hw.2.2.1)).elim
    (fun h => hc hb h l t he hl hw) id

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.narrow_or_paid
#print axioms Votes.Phase.Sparse.cutoff_from_narrow

