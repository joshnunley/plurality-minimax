import VoteTieMarked

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def netAt (e : A) (n : ℕ) (c : A → ℕ) :=
  n * cutoff A n * (((size A - 1) * univ.sup c - (n-(c e:ℝ))) * (1 - election c e))
    - (size A - 2) * (n-(c e:ℝ))

def joinCounts (e : A) (s : ℕ) (y : Sample (others e) l) :=
  addCount e s (count (includeOthers e ∘ y))

omit [Nontrivial A] [Fintype A] in
theorem joinCounts_self (e : A) (s : ℕ) (y : Sample (others e) l) : joinCounts e s y e = s := by
  have h : count (includeOthers e ∘ y) e = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ => (y i).property)
  rw [joinCounts,addCount,if_pos rfl,h,add_zero]

omit [Nontrivial A] [Fintype A] in
theorem joinCounts_other (e : A) (s : ℕ) (y : Sample (others e) l) (i : others e) :
    joinCounts e s y i = count y i := by
  rw [joinCounts,addCount,if_neg i.property.symm,zero_add]
  exact lift_count (includeOthers e) y i

omit [Nontrivial A] in
theorem joinCounts_max (e : A) (s : ℕ) (y : Sample (others e) l) :
    univ.sup (joinCounts e s y) = max s (peak y) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    by_cases hi : i=e
    · subst i
      rw [joinCounts_self]
      exact le_max_left _ _
    rw [show joinCounts e s y i = count y ⟨i,hi⟩ from joinCounts_other e s y ⟨i,hi⟩]
    exact (count_le y _).trans (le_max_right _ _)
  refine max_le ?_ (Finset.sup_le fun i _ => ?_)
  · exact (joinCounts_self e s y).symm.trans_le (le_sup (mem_univ e))
  rw [←joinCounts_other e s y i]
  exact le_sup (mem_univ _)

omit [Nontrivial A] in
theorem size_others (e : A) : size (others e) = size A - 1 := by
  rw [size,card_others,Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨e⟩),Nat.cast_one]
  rfl

theorem net_slice (e : A) (s l : ℕ) :
    (∑ x : Sample A (l+s), if count x e = s then netPrize e x else 0) =
    ((l+s).choose s:ℝ) *
      ∑ y : Sample (others e) l, netAt e (l+s) (joinCounts e s y) :=
  slice_sum e s l (netAt e (l+s))

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.joinCounts_max
#print axioms Votes.Phase.Sparse.net_slice

