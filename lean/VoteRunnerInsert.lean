import VoteRunnerWeight

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [Nontrivial A] in
theorem drop_range (k : Fin (l+1)) (x : Sample A (l+1)) :
    peak (dropOne k x) ≤ peak x ∧ peak x ≤ peak (dropOne k x) + 1 := by
  constructor
  · refine Finset.sup_le fun j _ => le_trans ?_ (count_le x j)
    rw [drop_count k x j]
    omega
  refine Finset.sup_le fun j _ => ?_
  rw [drop_count k x j]
  have := count_le (dropOne k x) j
  split <;> omega

omit [Nontrivial A] in
theorem extra_insert_half (e : A) {s : ℕ} (k : Fin (l+1)) (x : Sample (others e) (l+1))
    (h : peak (dropOne k x) < s) : 1/2 ≤ winExtra e s x := by
  have hm := (extra_best e s x).mpr (le_trans (drop_range k x).2 h)
  have hf : best (joinCounts e s x) ⊆ ({e,↑(x k)} : Finset A) := by
    intro i hi
    by_cases he : i=e
    · simp [he]
    by_contra hn
    have hne : x k ≠ (⟨i,he⟩ : others e) := by
      intro hh
      apply hn
      simp [hh]
    have hv := (best_iff _ _).mp hi e
    rw [joinCounts_self,show joinCounts e s x i = count x ⟨i,he⟩ from
      joinCounts_other e s x ⟨i,he⟩,drop_count k x,if_neg hne,zero_add] at hv
    exact h.not_ge (hv.trans (count_le (dropOne k x) _))
  have hc : (best (joinCounts e s x)).card ≤ 2 := by
    simpa [(x k).property.symm] using card_le_card hf
  rw [winExtra,elect_eq _ hm,one_div]
  exact inv_anti₀ (best_pos _ hm) (by exact_mod_cast hc)

/- Deleting one regular ballot when the distinguished name wins at
count s favors smaller regular maxima compared with winning at count s+1. -/
omit [Nontrivial A] in
theorem extra_cross (e : A) [Nonempty (others e)] (s : ℕ) (k : Fin (l+1))
    (x y : Sample (others e) (l+1))
    (h : peak (dropOne k x) < peak (dropOne k y)) :
    winExtra e s y * winExtra e (s+1) (dropOne k x) ≤
    winExtra e s x * winExtra e (s+1) (dropOne k y) := by
  rcases (extra_nonneg e s y).eq_or_lt with hz|hz
  · rw [←hz,zero_mul]
    exact mul_nonneg (extra_nonneg _ _ _) (extra_nonneg _ _ _)
  have hy := (extra_pos _ _ _).mp hz
  have hv := (drop_range k y).1.trans hy
  rw [extra_full e (by omega : peak (dropOne k x) < s+1),
    extra_full e (by omega : peak (dropOne k y) < s+1),mul_one,mul_one]
  rcases hy.eq_or_lt with hh|hh
  · exact (extra_half e hh.ge).trans (extra_insert_half e k x (h.trans_le hv))
  rw [extra_full e hh,extra_full e (lt_of_le_of_lt (drop_range k x).2
    (lt_of_le_of_lt (le_trans h (drop_range k y).1) hh))]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.extra_insert_half
#print axioms Votes.Phase.Sparse.extra_cross

