import VoteRunnerBoundary

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [Nontrivial A] in
theorem slice_count (e : A) (s : ℕ) (hs : s ≤ n) :
    (∑ x : Sample A n, if count x e = s then (1:ℝ) else 0) = sliceMass e n s := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hs
  have he := slice_sum e s l (fun _ => 1)
  simpa [sliceMass,Sample,size] using he

omit [Nontrivial A] in
theorem count_test_function (e : A) (n : ℕ) (f : ℕ → ℝ) :
    (∑ x : Sample A n, f (count x e)) = ∑ s ∈ range (n+1), f s * sliceMass e n s := by
  symm
  calc
    _ = ∑ s ∈ range (n+1), ∑ x : Sample A n,
        f s * (if count x e = s then (1:ℝ) else 0) := by
      refine sum_congr rfl fun s hs => ?_
      rw [←slice_count e s (Nat.le_of_lt_succ (mem_range.mp hs)),mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      have hx : count x e ∈ range (n+1) := mem_range.mpr
        (Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (by simp)))
      simp [mul_ite,hx]

omit [Nontrivial A] in
theorem slice_mass_total (e : A) (n : ℕ) : whole n (sliceMass e n) = size A ^ n := by
  simpa [whole,Sample,size] using (count_test_function e n (fun _ => 1)).symm

omit [Nontrivial A] in
theorem slice_mass_tail (e : A) (n h : ℕ) :
    above n h (sliceMass e n) =
    ∑ x : Sample A n, if h < count x e then (1:ℝ) else 0 := by
  rw [above,sum_filter]
  simpa only [ite_mul,one_mul,zero_mul] using
    (count_test_function e n (fun s => if h < s then 1 else 0)).symm

theorem slice_rival (e : A) (s : ℕ) (hs : s ≤ n) :
    (∑ x : Sample A n, if count x e = s then
      ((n:ℝ)-count x e)*(plurality x).val e else 0) = rivalMass e n s := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hs
  have he := slice_sum e s l (fun c => ((↑(l+s):ℝ)-c e)*election c e)
  refine he.trans ?_
  rw [rivalMass,Nat.add_sub_cancel,extraMass,mul_sum (a:=(l:ℝ))]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  change ((↑(l+s):ℝ)-joinCounts e s y e)*winExtra e s y = _
  rw [joinCounts_self,Nat.cast_add,add_sub_cancel_right]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.slice_mass_total
#print axioms Votes.Phase.Sparse.slice_mass_tail
#print axioms Votes.Phase.Sparse.slice_rival

