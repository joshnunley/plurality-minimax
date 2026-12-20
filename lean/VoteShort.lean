import VoteCounts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

/-- Certify the exact tie class without evaluating a supremum explicitly. -/
theorem exact_winners (x : Sample A n) (s : Finset A) (r : ℕ) (h : s.Nonempty)
    (hi : ∀ i ∈ s, count x i = r) (ho : ∀ i ∉ s, count x i < r) : winners x = s := by
  obtain ⟨a, ha⟩ := h
  have he : peak x = r := by
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      by_cases hj : j ∈ s
      · exact (hi j hj).le
      exact (ho j hj).le
    · rw [← hi a ha]; exact count_le x a
  ext j
  simp only [winners, mem_filter, mem_univ, true_and, he]
  exact ⟨fun hj => Classical.byContradiction fun hn => (ho j hn).ne hj, hi j⟩

variable [Nonempty A]

theorem singleton_winner (x : Sample A n) (a : A) (he : winners x = {a}) (i : A) :
    (plurality x).val i = (pure a).val i := by
  simp [plurality, he, pure, eq_comm]

theorem one_law (p : Dist A) (i : A) : law (plurality (n := 1)) p.val i = p.val i := by
  have he (x : Sample A 1) : winners x = {x 0} := by
    apply exact_winners x _ 1 (singleton_nonempty _)
    · simp [count, -sum_boole, card_filter]
    · intro j hj
      simp only [mem_singleton] at hj
      simp [count, -sum_boole, card_filter, Ne.symm hj]
  let e : Sample A 1 ≃ A := Equiv.piUnique (fun _ => A)
  unfold law
  calc
    _ = ∑ a, p.val a * (pure a).val i := by
      refine Fintype.sum_equiv e _ _ fun x => ?_
      rw [singleton_winner x _ (he x)]
      change _ = p.val (x 0) * (pure (x 0)).val i
      simp [mass]
    _ = _ := by simp [pure, mul_ite]

theorem pair_sample (x : Sample A 2) (i : A) :
    2 * (plurality x).val i = (pure (x 0)).val i + (pure (x 1)).val i := by
  by_cases ha : x 0 = x 1
  · have he : winners x = {x 1} := by
      apply exact_winners x _ 2 (singleton_nonempty _)
      · simp [count, -sum_boole, card_filter, Fin.sum_univ_two, ha]
      · intro j hj
        simp only [mem_singleton] at hj
        simp [count, -sum_boole, card_filter, Fin.sum_univ_two, ha, Ne.symm hj]
    rw [singleton_winner x _ he, ha, two_mul]
  have he : winners x = {x 0, x 1} := by
    apply exact_winners x _ 1 (insert_nonempty _ _)
    · intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl|rfl <;> simp [count, -sum_boole, card_filter, Fin.sum_univ_two, ha, Ne.symm ha]
    · intro j hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      simp [count, -sum_boole, card_filter, Fin.sum_univ_two, Ne.symm hj.1, Ne.symm hj.2]
  simp only [plurality, he, card_insert_of_notMem (by simpa using ha : x 0 ∉ ({x 1} : Finset A)),
    card_singleton, mem_insert, mem_singleton, pure]
  by_cases hi : x 0 = i
  · subst i; norm_num [ha, Ne.symm ha]
  by_cases hj : x 1 = i
  · subst i; norm_num [ha, Ne.symm ha]
  simp [hi, hj, Ne.symm hi, Ne.symm hj]

theorem two_law (p : Dist A) (i : A) : law (plurality (n := 2)) p.val i = p.val i := by
  have he : 2 * law (plurality (n := 2)) p.val i = p.val i + p.val i := by
    unfold law
    rw [mul_sum]
    calc
      _ = ∑ z : A × A, p.val z.1 * p.val z.2 *
            ((pure z.1).val i + (pure z.2).val i) := by
          refine Fintype.sum_equiv (finTwoArrowEquiv A) _ _ fun x => ?_
          rw [mul_left_comm, pair_sample, mass, Fin.prod_univ_two]
          rfl
      _ = _ := by
          rw [Fintype.sum_prod_type]
          simp only [mul_add, sum_add_distrib, ← sum_mul, ← mul_sum, p.total, mul_one]
          simp [pure, mul_ite, ← sum_mul, p.total]
  linarith

end Votes

#print axioms Votes.one_law
#print axioms Votes.two_law
