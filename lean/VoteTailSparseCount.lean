import VoteTailPair

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem sparse_single (e : A) (hn : 2 ≤ n) (hm : n ≤ Fintype.card A) :
    countAtom e (n-1) 1 ≤ ((n:ℝ)*u A)*(1-u A)^(n-1) := by
  have he := one_ballot_for e (show 0 < n-1 by omega)
  have hx : (n:ℝ)*u A ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ size A by unfold size;exact_mod_cast hm)
      (u_pos _).le).trans_eq (size_u A)
  have hu : (n:ℝ)-1 ≤ n*(1-u A) := by linarith
  apply le_of_mul_le_mul_left _ (size_pos A)
  rw [he,Nat.cast_sub (by omega),Nat.cast_one,←mul_assoc,mul_left_comm (size A),size_u,
    mul_one,show n-1-1=n-2 by omega,show n-1=n-2+1 by omega,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg (sub_nonneg.mpr (u_lt_one A).le) (n-2))]

theorem sparse_prob_lower (e : A) (hn : 83 ≤ n) (hm : n ≤ Fintype.card A) :
    (1476/100)*(n*u A) ≤ size A*countTail e n 1 := by
  have hh : countAtom e n 2 ≤ countTail e n 1 := by
    apply avg_le (uniform A)
    intro x
    split <;> split <;> first | omega | norm_num
  have hp : 36/100 ≤ (1-u A)^(n-2) :=
    (sparse_nonhits A (by omega : 1≤n) hm).trans
      (pow_le_pow_of_le_one (sub_nonneg.mpr (u_lt_one A).le)
        (sub_le_self _ (u_pos A).le) (by omega))
  have hv : (83:ℝ) ≤ n := by exact_mod_cast hn
  have he : (1476/100)*(n:ℝ)*2 ≤ n*((n:ℝ)-1)*(1-u A)^(n-2) := by
    have ht := mul_le_mul (show (82:ℝ) ≤ (n:ℝ)-1 by linarith) hp
      (by norm_num) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) n)]
  apply le_of_mul_le_mul_left _ (size_pos A)
  linarith only [he,two_ballots_for e (by omega : 2 ≤ n),
    mul_le_mul_of_nonneg_left hh (sq_nonneg (size A)),
    congrArg (fun t : ℝ => n*t) (size_u A)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.sparse_single
#print axioms Votes.Phase.Sparse.sparse_prob_lower

