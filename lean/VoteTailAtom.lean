import VoteTailMiddle

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem atom_words (e : A) (n h : ℕ) : size A^n * countAtom e n h = sliceMass e n h := by
  by_cases hh : h ≤ n
  · rw [←slice_count e h hh,uniform_total];rfl
  have hz (x : Sample A n) : count x e ≠ h := by
    have hu : count x e ≤ n := (card_filter_le _ _).trans_eq (by simp)
    omega
  simp [countAtom,unifMean,hz,sliceMass,Nat.choose_eq_zero_of_lt (lt_of_not_ge hh)]

theorem atom_next (e : A) (n h : ℕ) :
    size A * countAtom e (n+1) (h+1) =
    countAtom e n h + (size A-1)*countAtom e n (h+1) := by
  have hh := bin_step (size (others e)) 0 n h
  simp only [binWeight,add_zero,one_pow,mul_one,one_mul,sub_zero] at hh
  apply mul_left_cancel₀ (pow_ne_zero n (size_pos A).ne')
  rw [←mul_assoc,←pow_succ,atom_words,mul_add,atom_words,
    mul_left_comm (size A^n),atom_words,←size_others]
  exact hh

theorem atom_increment (e : A) (n h : ℕ) :
    (size A - 1)*↑(h+1)*countAtom e n (h+1) = countAtom e n h * ↑(n-h) := by
  apply mul_left_cancel₀ (pow_ne_zero n (size_pos A).ne')
  rw [mul_left_comm (size A^n),atom_words,←mul_assoc (size A^n),atom_words,←size_others]
  exact adjacent_mass e n h

theorem atom_height (e : A) (n h : ℕ) :
    size A * ↑(h+1)*countAtom e (n+1) (h+1) = ↑(n+1)*countAtom e n h := by
  by_cases hh : h ≤ n
  · have hi := atom_increment e n h
    rw [Nat.cast_sub hh] at hi
    simp only [Nat.cast_succ] at hi ⊢
    linarith only [hi,congrArg (fun t : ℝ => (h+1)*t) (atom_next e n h)]
  have hz (l j : ℕ) (hj : l < j) : countAtom e l j = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero l (size_pos A).ne')
    rw [atom_words,mul_zero,sliceMass,Nat.choose_eq_zero_of_lt hj,Nat.cast_zero,zero_mul]
  rw [hz _ _ (by omega),hz _ _ (by omega),mul_zero,mul_zero]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.atom_next
#print axioms Votes.Phase.Sparse.atom_height

