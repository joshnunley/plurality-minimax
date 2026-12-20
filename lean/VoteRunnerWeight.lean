import VoteTieRegion

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def winExtra (e : A) (s : ℕ) (y : Sample (others e) l) :=
  election (joinCounts e s y) e

omit [Nontrivial A] in
theorem extra_best (e : A) (s : ℕ) (y : Sample (others e) l) :
    e ∈ best (joinCounts e s y) ↔ peak y ≤ s := by
  simp only [best,mem_filter,mem_univ,true_and,joinCounts_self,joinCounts_max]
  omega

omit [Nontrivial A] in
theorem extra_nonneg (e : A) (s : ℕ) (y : Sample (others e) l) : 0 ≤ winExtra e s y := by
  unfold winExtra election
  split <;> positivity

omit [Nontrivial A] in
theorem extra_pos (e : A) (s : ℕ) (y : Sample (others e) l) :
    0 < winExtra e s y ↔ peak y ≤ s := by
  rw [←extra_best]
  by_cases h : e ∈ best (joinCounts e s y)
  · rw [winExtra,elect_eq _ h]
    exact iff_of_true (inv_pos.mpr (best_pos _ h)) h
  rw [winExtra,elect_zero _ h]
  exact iff_of_false (lt_irrefl _) h

omit [Nontrivial A] in
theorem extra_full (e : A) {s : ℕ} {y : Sample (others e) l} (h : peak y < s) :
    winExtra e s y = 1 := by
  have hm := (extra_best e s y).mpr h.le
  have hs : best (joinCounts e s y) = {e} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hm,fun i hi => ?_⟩
    by_contra he
    have hv := (best_iff _ _).mp hi e
    rw [joinCounts_self,show joinCounts e s y i = count y ⟨i,he⟩ from
      joinCounts_other e s y ⟨i,he⟩] at hv
    exact h.not_ge (hv.trans (count_le y _))
  rw [winExtra,elect_eq _ hm,hs]
  simp

omit [Nontrivial A] in
theorem extra_at_most (e : A) (s : ℕ) (y : Sample (others e) l) : winExtra e s y ≤ 1 := by
  by_cases h : e ∈ best (joinCounts e s y)
  · rw [winExtra,elect_eq _ h]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (card_pos.mpr ⟨_,h⟩))
  rw [winExtra,elect_zero _ h]
  exact zero_le_one

omit [Nontrivial A] in
theorem extra_half (e : A) [Nonempty (others e)] {s : ℕ}
    {y : Sample (others e) l} (h : s ≤ peak y) : winExtra e s y ≤ 1/2 := by
  by_cases h₀ : e ∈ best (joinCounts e s y)
  · obtain ⟨i,hi⟩ := has_winner y
    apply half_tied i.property _ h₀
    exact mem_filter.mpr ⟨mem_univ _,by rw [joinCounts_other,joinCounts_max,
      max_eq_right h,(mem_filter.mp hi).2]⟩
  rw [winExtra,elect_zero _ h₀]
  norm_num

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.extra_pos
#print axioms Votes.Phase.Sparse.extra_half

