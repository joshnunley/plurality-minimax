import VoteFieldRestore

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


omit [Nontrivial A] in
theorem peak_add_exact (x : Sample A n) (i : A) :
    peak (addVote i x) = (if count x i = peak x then 1 else 0) + peak x := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    have hj := count_le x j
    rw [count_add]
    by_cases h : i = j
    · subst j
      split_ifs <;> omega
    rw [if_neg h]
    omega
  by_cases h : count x i = peak x
  · have hh := count_le (addVote i x) i
    rw [count_add,if_pos rfl,h] at hh
    rwa [if_pos h]
  rw [if_neg h,zero_add]
  refine Finset.sup_le fun j _ => le_trans ?_ (count_le _ j)
  rw [count_add]
  omega

def extraLeaders (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :=
  unifMean (fun x : Sample A n => ((winners x).card:ℝ)) - 1

theorem extra_nn (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :
    0 ≤ extraLeaders A n := by
  rw [extraLeaders,sub_nonneg]
  rw [←const_avg (uniform A) n 1]
  apply avg_le
  intro x
  exact_mod_cast card_pos.mpr (has_winner x)

theorem field_increment (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :
    size A * (slope A (n+1) - slope A n) = extraLeaders A n := by
  have h (x : Sample A n) : (∑ i, (uniform A).val i * (peak (addVote i x):ℝ)) =
      u A * (winners x).card + peak x := by
    simp only [peak_add_exact,Nat.cast_add,mul_add,sum_add_distrib,←sum_mul,Dist.total,one_mul]
    simp only [uniform,←mul_sum,apply_ite Nat.cast,Nat.cast_zero,Nat.cast_one,sum_boole,winners]
  have ht := avg_cons (uniform A) (fun x : Sample A (n+1) => (peak x:ℝ))
  unfold addVote at h
  simp_rw [h] at ht
  rw [add_avg,mul_avg] at ht
  change size A * ((avg (uniform A) (fun x : Sample A (n+1) => (peak x:ℝ)) - ↑(n+1)*u A)
      - (avg (uniform A) (fun x : Sample A n => (peak x:ℝ)) - ↑n*u A)) =
    avg (uniform A) (fun x : Sample A n => ((winners x).card:ℝ)) - 1
  rw [ht,Nat.cast_succ]
  have he := congrArg (fun r : ℝ => r * avg (uniform A)
    (fun x : Sample A n => ((winners x).card:ℝ))) (size_u A)
  linarith only [he,size_u A]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.peak_add_exact
#print axioms Votes.Phase.Sparse.extra_nn
#print axioms Votes.Phase.Sparse.field_increment

