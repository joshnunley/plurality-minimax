import VoteFieldErase

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


omit [Nontrivial A] in
theorem erased_slice (e : A) [Nonempty (others e)] (s : ℕ) (hs : s ≤ n) :
    (∑ x : Sample A n, if count x e = s then erasedScore e x else 0) =
     sliceMass e n s * slope (others e) (n-s) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hs
  let f := fun c : A → ℕ => (oppMax e c:ℝ) - ((↑(l+s):ℝ)-c e)*u (others e)
  refine (slice_sum e s l f).trans ?_
  have he (y : Sample (others e) l) :
      f (addCount e s (count (includeOthers e ∘ y))) =
      (peak y:ℝ) - l * u (others e) := by
    change (oppMax e (joinCounts e s y):ℝ) -
      ((↑(l+s):ℝ)-joinCounts e s y e)*u (others e) = _
    rw [opp_count,joinCounts_self,Nat.cast_add,add_sub_cancel_right]
  simp_rw [he]
  rw [sliceMass,Nat.add_sub_cancel,mul_assoc,uniform_total,slope]
  simp only [unifMean,mul_sub,sum_sub_distrib,←sum_mul,sum_mass _ (uniform _).total,one_mul]

theorem countAtom_sum (e : A) (n : ℕ) :
    ∑ s ∈ range (n+1), countAtom e n s = 1 := by
  apply mul_left_cancel₀ (pow_ne_zero n (size_pos A).ne')
  rw [mul_sum,mul_one]
  simp_rw [atom_words]
  exact slice_mass_total e n

theorem field_slices (e : A) [Nonempty (others e)] (n : ℕ) :
    ∑ s ∈ range (n+1), countAtom e n s * slope (others e) (n-s) =
      slope A n - u A * gapMean A n := by
  rw [←erased_mean e]
  apply mul_left_cancel₀ (pow_ne_zero n (size_pos A).ne')
  rw [mul_sum,←uniform_total]
  simp_rw [←mul_assoc,atom_words]
  rw [sum_congr rfl (fun s hs => (erased_slice e s
    (Nat.le_of_lt_succ (mem_range.mp hs))).symm),sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hx : count x e ∈ range (n+1) := mem_range.mpr
    (Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (by simp)))
  simp [hx]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.erased_slice
#print axioms Votes.Phase.Sparse.countAtom_sum
#print axioms Votes.Phase.Sparse.field_slices

