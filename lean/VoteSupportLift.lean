import VoteAtomThreeCases

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

section
variable {B : Type} [Fintype B] [DecidableEq B]

def liftLaw (e : B ↪ A) (q : Dist B) : Dist A where
  val i := ∑ j, if e j = i then q.val j else 0
  nn i := sum_nonneg fun j _ => by split <;> first | exact q.nn _ | exact le_rfl
  total := by rw [sum_comm];simp [q.total]

omit [Nontrivial A] [DecidableEq B] in
theorem lift_inside (e : B ↪ A) (q : Dist B) (j : B) :
    (liftLaw e q).val (e j) = q.val j := by
  classical
  simp [liftLaw,e.injective.eq_iff]

omit [Nontrivial A] [DecidableEq B] in
theorem lift_outside (e : B ↪ A) (q : Dist B) (i : A) (hi : ∀ j, e j ≠ i) :
    (liftLaw e q).val i = 0 := by simp [liftLaw,hi]

omit [Nontrivial A] [Fintype A] [Fintype B] in
theorem lift_count (e : B ↪ A) (x : Sample B n) (j : B) :
    count (e ∘ x) (e j) = count x j := by simp [count,e.injective.eq_iff]

omit [Nontrivial A] in
theorem lift_peak (e : B ↪ A) (x : Sample B n) : peak (e ∘ x) = peak x := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    by_cases h : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h
      rw [lift_count]
      exact count_le _ _
    push Not at h
    simp [count,h]
  apply Finset.sup_le
  intro j _
  rw [←lift_count e x j]
  exact count_le _ _

omit [Nontrivial A] [DecidableEq B] in
theorem lift_mean (e : B ↪ A) (q : Dist B) (f : Sample A n → ℝ) :
    mean (liftLaw e q) f = mean q (fun x => f (e ∘ x)) := by
  let g := fun (y : Sample A n) (k : Fin n) (j : B) => if e j = y k then q.val j else 0
  have he (y : Sample A n) : mass (liftLaw e q).val y =
      ∑ x : Sample B n, if e ∘ x = y then mass q.val x else 0 := by
    change (∏ k, ∑ j, g y k j) = _
    rw [Fintype.prod_sum (κ:=fun _ : Fin n => B) (g y)]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : e ∘ x = y
    · subst y
      simp [g,mass]
    rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)
  unfold mean
  simp_rw [he,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [Nontrivial A] in
theorem lift_max (e : B ↪ A) (q : Dist B) (n : ℕ) :
    maxMean (liftLaw e q) n = maxMean q n := by
  rw [maxMean,maxMean,lift_mean]
  simp only [lift_peak]

end

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.lift_mean
#print axioms Votes.Phase.Sparse.lift_max

