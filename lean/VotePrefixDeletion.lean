import VotePrefixTail

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

variable {W : Finset A}

omit [Nontrivial A] [Fintype A] in
theorem kill_extra (W : Finset A) (e j : A) (he : e ∉ W) :
    mask W j = if bonusIndex e j = 0 then mask (insert e W) j else 0 := by
  by_cases hj : j=e
  · subst j; simp [mask,he,bonusIndex]
  simp [bonusIndex,hj,mask]

omit [Nontrivial A] [Fintype A] in
theorem kill_mass (W : Finset A) (e : A) (he : e ∉ W) (x : Sample A l) :
    mass (mask W) x = if count x e = 0 then mass (mask (insert e W)) x else 0 := by
  have hx : count x e = 0 ↔ ∀ i, x i ≠ e := by simp [count,Finset.filter_eq_empty_iff]
  by_cases h : count x e = 0
  · rw [if_pos h]
    refine prod_congr rfl fun j _ => ?_
    simp [mask,(hx.mp h) j]
  rw [if_neg h]
  obtain ⟨i,hi⟩ := not_forall.mp (mt hx.mpr h)
  exact prod_eq_zero (mem_univ i) (by simp [mask,not_not.mp hi,he])

theorem deletion (W : Finset A) (e : A) (he : e ∉ W) (a b : A) (n l t : ℕ) :
    PrefixEntry (insert e W) a b e n l t 0 ↔
    0 ≤ ∑ z : Sample A l × A, mass (mask W) z.1 * mask W z.2 *
      chargeWord a b n t z.1 z.2 := by
  unfold PrefixEntry
  apply iff_of_eq
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [kill_mass W e he,kill_extra W e _ he]
  split_ifs <;> first | omega | ring

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.deletion

