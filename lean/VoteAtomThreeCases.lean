import VoteAtomFour

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [Nontrivial A] in
theorem regular_min (hp : Profile p a b) : 2 ≤ (regulars p b).card := by
  have hh : {a,b} ⊆ regulars p b := by
    intro i hi
    rcases (show i=a ∨ i=b by simpa using hi) with rfl|rfl
    · exact mem_filter.mpr ⟨mem_univ _,hp.2.2.1⟩
    exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  simpa [hp.1] using card_le_card hh

omit [Nontrivial A] [DecidableEq A] in
theorem residual_lt (hp : Profile p a b) : residualMass p b < p.val a := by
  rw [hp.2.2.1]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp.2.2.2.2 with he|he
  · simpa [residualMass,card_eq_zero.mp he] using hp.2.1
  obtain ⟨i,hi⟩ := card_eq_one.mp he
  have hh : i ∈ Pack.thin p b := by simp [hi]
  simpa [residualMass,hi] using (Pack.thin_iff.mp hh).2

def TwoOrThree (p : Dist A) (a b : A) :=
  0 < residualMass p b ∧ residualMass p b < p.val a ∧
    ((regulars p b).card = 2 ∧ residualMass p b + 2*p.val a = 1 ∨
     (regulars p b).card = 3 ∧ residualMass p b + 3*p.val a = 1)

theorem only_two_or_three (hp : Profile p a b) (hn : 0 < n) (hb : ¬ Budget p b n)
    (hm : (regulars p b).card < 4) : TwoOrThree p a b := by
  have h₀ := (only_large_residual hp hn hb).2
  have h₁ := regular_mass hp
  have hh := regular_min hp
  refine ⟨pos_of_mul_pos_right (zero_lt_one.trans h₀) (by positivity),residual_lt hp,?_⟩
  rcases (show (regulars p b).card = 2 ∨ (regulars p b).card = 3 by omega) with he|he
  · exact Or.inl ⟨he,by simpa [he] using h₁⟩
  exact Or.inr ⟨he,by simpa [he] using h₁⟩

theorem cutoff_from_three (hn : 9 ≤ n)
    (ht : 3 ≤ Fintype.card A → 9 ≤ n → ∀ (p : Dist A) (a b : A), Profile p a b →
      NeedTie p a b n ∧
      (¬ Budget p b n → (n ≤ 91 ∨ TwoOrThree p a b) → Exception p a b n)) : Conclusion A n := by
  apply cutoff_from_ties (by omega)
  intro hm hv p a b hp
  obtain ⟨hd,hc⟩ := ht hm hv p a b hp
  refine ⟨hd,fun hb l t he hl hw => ?_⟩
  by_cases hn' : n ≤ 91
  · exact hc hb (Or.inl hn') l t he hl hw
  rcases lt_or_ge (regulars p b).card 4 with hs|hs
  · exact hc hb (Or.inr (only_two_or_three hp (by omega) hb hs)) l t he hl hw
  exact four_paid hp he hw (hd l t he hl hw.2.2.1) (by omega) hs

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.only_two_or_three
#print axioms Votes.Phase.Sparse.cutoff_from_three

