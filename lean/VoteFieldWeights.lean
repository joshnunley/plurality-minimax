import VoteFieldLeader

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


theorem atom_survival_sum (e : A) (n : ℕ) (f : ℕ → ℝ) :
    ∑ s ∈ range (n+1), countAtom e n s * ∑ j ∈ range s, f j =
    ∑ j ∈ range n, countTail e n j * f j := by
  have h (s : ℕ) (hs : s ∈ range (n+1)) :
      ∑ j ∈ range s, f j = ∑ j ∈ range n, if j < s then f j else 0 := by
    have he : (range n).filter (fun j => j < s) = range s := by
      simp only [mem_range] at hs
      ext j
      simp only [mem_filter,mem_range]
      omega
    rw [←sum_filter,he]
  rw [sum_congr rfl (fun s hs => congrArg (countAtom e n s * ·) (h s hs))]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  apply mul_left_cancel₀ (pow_ne_zero n (size_pos A).ne')
  rw [←mul_assoc,←mass_above,mul_sum,above,sum_mul,sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [←mul_assoc,atom_words]
  split_ifs <;> simp

theorem restore_step (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    {s n : ℕ} (hs : s ≤ n) :
    size A * (slope A n - slope A (n-s)) =
    ∑ j ∈ range s, extraLeaders A (n-(j+1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ,←ih (by omega),←field_increment,
      show n-(s+1)+1=n-s by omega]
    ring

theorem restoration_ties (e : A) [Nontrivial (others e)] (n : ℕ) :
    restoration e n = ∑ j ∈ range n, countTail e n j *
      extraLeaders (others e) (n-(j+1)) := by
  rw [←atom_survival_sum e n (fun j => extraLeaders (others e) (n-(j+1))),restoration,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [mul_left_comm,restore_step _ (Nat.le_of_lt_succ (mem_range.mp hs))]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.atom_survival_sum
#print axioms Votes.Phase.Sparse.restoration_ties

