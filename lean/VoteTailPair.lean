import VoteTailSparse

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

open Real

theorem sparse_nonhits (A : Type) [Fintype A] [Nontrivial A] (hn : 1 ≤ n)
    (hm : n ≤ Fintype.card A) : 36/100 ≤ (1-u A)^(n-1) := by
  have hv : (n:ℝ)*u A ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ size A by unfold size;exact_mod_cast hm)
      (u_pos _).le).trans_eq (size_u A)
  have he : 36/100 ≤ exp (-1) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ -(1/32)+1)
      (add_one_le_exp _) 32
    rw [←exp_nat_mul,show (↑(32:ℕ):ℝ)* -(1/32) = -1 by norm_num] at h
    norm_num at h
    linarith only [h]
  have h₀ : 0 < 1-u A := sub_pos.mpr (u_lt_one _)
  apply le_trans he
  apply le_trans (b:=(exp (-(u A/(1-u A))))^(n-1))
  · rw [←exp_nat_mul,exp_le_exp,mul_neg,Nat.cast_sub hn,Nat.cast_one,←mul_div_assoc]
    have h₁ : ((n:ℝ)-1)*u A/(1-u A) ≤ 1 := (div_le_one h₀).mpr (by linarith)
    linarith
  apply pow_le_pow_left₀ (exp_pos _).le
  rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
  have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (u A/(1-u A))) h₀.le
  rw [mul_add,mul_div_cancel₀ _ h₀.ne'] at hu
  linarith only [hu]

theorem count_tail_pair (e : A) (n : ℕ) :
    1-countTail e n 1 = countAtom e n 0 + countAtom e n 1 := by
  rw [←no_more]
  unfold avg countAtom unifMean
  rw [←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  split <;> split <;> split <;> first | omega | ring

theorem pair_mass (e : A) (hn : 0 < n) :
    1-countTail e n 1 =
      (1-u A)^(n-1)+(1-u A)*countAtom e (n-1) 1 := by
  rw [count_tail_pair,no_ballots_for]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  have he := atom_next e l 0
  rw [no_ballots_for,Nat.zero_add] at he
  change (1-u A)^(l+1)+countAtom e (l+1) 1 = _
  apply mul_left_cancel₀ (size_pos A).ne'
  rw [pow_succ]
  linarith only [he,congrArg (fun t : ℝ => t*((1-u A)^l-countAtom e l 1)) (size_u A)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.sparse_nonhits
#print axioms Votes.Phase.Sparse.pair_mass

