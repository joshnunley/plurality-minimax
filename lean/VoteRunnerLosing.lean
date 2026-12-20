import VoteRunnerPeak

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def oppMax (e : A) (c : A → ℕ) := (univ.erase e).sup c

omit [Nontrivial A] in
theorem opp_count (e : A) (s : ℕ) (y : Sample (others e) l) :
    oppMax e (joinCounts e s y) = peak y := by
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    let i : others e := ⟨j,(mem_erase.mp hj).1⟩
    exact (joinCounts_other e s y i).trans_le (count_le y i)
  refine Finset.sup_le fun i _ => ?_
  rw [←joinCounts_other e s y i]
  exact le_sup (mem_erase.mpr ⟨i.property,mem_univ _⟩)

omit [Nontrivial A] in
theorem opp_perm (π : Equiv.Perm A) (e : A) (x : Sample A n) :
    oppMax (π e) (count (label π x)) = oppMax e (count x) := by
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    obtain ⟨i,rfl⟩ := π.surjective j
    rw [count_label]
    exact le_sup (mem_erase.mpr ⟨fun he => (mem_erase.mp hj).1 (congrArg π he),mem_univ _⟩)
  refine Finset.sup_le fun i hi => ?_
  rw [←count_label π]
  exact le_sup (mem_erase.mpr ⟨π.injective.ne (mem_erase.mp hi).1,mem_univ _⟩)

def oppWord (e : A) (x : Sample A n) :=
  ((size A - 1)*oppMax e (count x) - ((n:ℝ)-count x e)) * (plurality x).val e

theorem opp_slice (e : A) (s : ℕ) (hs : s ≤ n) :
    (∑ x : Sample A n, if count x e = s then oppWord e x else 0) =
      rivalExcess e n s := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hs
  let f := fun c : A → ℕ => ((size A-1)*oppMax e c - ((↑(l+s):ℝ)-c e)) * election c e
  refine (slice_sum e s l f).trans ?_
  have he (y : Sample (others e) l) :
      f (addCount e s (count (includeOthers e ∘ y))) =
      size (others e) * (winExtra e s y * peak y) - l * winExtra e s y := by
    change ((size A-1)*oppMax e (joinCounts e s y) - ((↑(l+s):ℝ)-joinCounts e s y e))
      * winExtra e s y = _
    rw [opp_count,joinCounts_self,Nat.cast_add,add_sub_cancel_right,size_others]
    ring
  simp_rw [he]
  rw [sum_sub_distrib,←mul_sum,←mul_sum,rivalExcess,rivalMass,Nat.add_sub_cancel,mul_sub]
  rfl

theorem opp_whole (e : A) (n : ℕ) :
    whole n (rivalExcess e n) = ∑ x : Sample A n, oppWord e x := by
  unfold whole
  rw [sum_congr rfl (fun s hs => (opp_slice e s
    (Nat.le_of_lt_succ (mem_range.mp hs))).symm),sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hx : count x e ∈ range (n+1) := mem_range.mpr
    (Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (by simp)))
  simp [hx]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.opp_count
#print axioms Votes.Phase.Sparse.opp_slice
#print axioms Votes.Phase.Sparse.opp_whole

