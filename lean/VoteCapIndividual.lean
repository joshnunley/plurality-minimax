import VoteCapMoment

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [Nontrivial A] in
theorem single_tail_votes (e : A) (n h : ℕ) :
    above n h (regularVotes e n) =
      ∑ x : Sample A n, if h < count x e then ((n:ℝ)-count x e) else 0 := by
  rw [above,sum_filter,count_test_function e n (fun s => if h < s then ((n:ℝ)-s) else 0)]
  refine sum_congr rfl fun s hs => ?_
  have hv := Nat.le_of_lt_succ (mem_range.mp hs)
  rw [regularVotes,Nat.cast_sub hv,ite_mul,zero_mul,mul_comm]

theorem single_tail_moment (e : A) {h : ℕ} (hh : h ≤ n) :
    size A * unifMean (fun x : Sample A n =>
      if h < count x e then ((n:ℝ)-count x e) else 0) =
    (size A-1)*n*countTail e n h - (n:ℝ)*(size A-1)/size A*countAtom e (n-1) h := by
  have he := votes_above e hh
  rw [single_tail_votes e n h,uniform_total,mass_above] at he
  have hu := atom_erase e hh
  have hp := (size_pos A).ne'
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero n (size_pos A).ne')
  linarith only [hu,congrArg (fun y : ℝ => size A*y) he]

def overCount (h s : ℕ) : ℝ := if h < s then (s:ℝ) - ↑(h+1) else 0

theorem overCount_nn (h s : ℕ) : 0 ≤ overCount h s := by
  unfold overCount
  split
  next hs => exact sub_nonneg.mpr (Nat.cast_le.mpr hs)
  exact le_rfl

theorem max_over (h : ℕ) (x : Sample A n) :
    overCount h (peak x) ≤ ∑ i, overCount h (count x i) := by
  obtain ⟨i,hi⟩ := has_winner x
  rw [←(mem_filter.mp hi).2]
  exact single_le_sum (f:=fun j => overCount h (count x j))
    (fun j _ => overCount_nn h _) (mem_univ i)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.single_tail_moment
#print axioms Votes.Phase.Sparse.max_over

