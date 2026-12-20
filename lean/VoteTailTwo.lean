import VoteTailMode

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem no_ballots_for (e : A) (n : ℕ) :
    countAtom e n 0 = (1-u A)^n := by
  apply mul_left_cancel₀ (pow_ne_zero n (size_pos A).ne')
  rw [atom_words,sliceMass,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,
    size_others,←mul_pow,mul_sub,mul_one,size_u]

theorem one_ballot_for (e : A) (hn : 0 < n) :
    size A * countAtom e n 1 = n*(1-u A)^(n-1) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.zero_add,Nat.cast_one,mul_one,Nat.add_sub_cancel,no_ballots_for] using
    atom_height e l 0

theorem two_ballots_for (e : A) (hn : 2 ≤ n) :
    2 * size A ^ 2 * countAtom e n 2 = n*((n:ℝ)-1)*(1-u A)^(n-2) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h₀ := atom_height e (l+1) 1
  have h₁ := one_ballot_for e (by omega : 0<l+1)
  change size A * (2:ℝ) * countAtom e (l+2) 2 = ↑(l+2) * countAtom e (l+1) 1 at h₀
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h₀ h₁ ⊢
  linarith only [congrArg (fun t : ℝ => size A*t) h₀,
    congrArg (fun t : ℝ => ((l:ℝ)+1+1)*t) h₁]

theorem two_ballot_bound (e : A) (hn : 2 ≤ n) (hm : (n:ℝ) ≤ r * size A) :
    countAtom e n 2 ≤ r^2/2 * (1-u A)^(n-2) := by
  have hh : (n:ℝ)*((n:ℝ)-1) ≤ (r * size A)^2 := by
    nlinarith only [sq_le_sq₀ (Nat.cast_nonneg (α:=ℝ) n)
      ((Nat.cast_nonneg (α:=ℝ) n).trans hm) |>.mpr hm,Nat.cast_nonneg (α:=ℝ) n]
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 2) (pow_pos (size_pos A) 2))
  rw [two_ballots_for e hn]
  linarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg (sub_nonneg.mpr (u_lt_one A).le) (n-2))]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.one_ballot_for
#print axioms Votes.Phase.Sparse.two_ballots_for
#print axioms Votes.Phase.Sparse.two_ballot_bound

