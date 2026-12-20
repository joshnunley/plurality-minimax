import VoteThreeQuarters

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

def clean (x : Sample A n) : ℝ := if peak x ≤ 1 then 1 else 0

omit [Nontrivial A] in
theorem clean_step (x : Sample A n) (j : A) :
    clean x * (1 - (count x j:ℝ)) ≤ clean (addVote j x) := by
  by_cases h : peak x ≤ 1
  · rw [clean,if_pos h,one_mul]
    rcases (count_le x j).trans h |>.eq_or_lt with hj|hj
    · rw [hj,Nat.cast_one,sub_self,clean]
      split <;> norm_num
    have hf := fresh h (show count x j = 0 by omega)
    rw [clean,if_pos hf.le]
    exact sub_le_self _ (Nat.cast_nonneg _)
  rw [clean,if_neg h,zero_mul,clean]
  split <;> norm_num

omit [Nontrivial A] in
theorem fresh_prob [Nonempty A] (n : ℕ) :
    (1-(n:ℝ)*u A)*avg (uniform A) (clean (n:=n)) ≤ avg (uniform A) (clean (n:=n+1)) := by
  have hx (x : Sample A n) : (1-(n:ℝ)*u A)*clean x ≤
      ∑ j, (uniform A).val j * clean (addVote j x) := by
    apply le_trans _ (sum_le_sum (s:=univ) fun j _ =>
      mul_le_mul_of_nonneg_left (clean_step x j) ((uniform A).nn j))
    have h₀ : ∑ i, (uniform A).val i * (count x i:ℝ) = u A*n := by
      change (∑ i, u A * (count x i:ℝ)) = _
      rw [←mul_sum,count_total]
    simp only [mul_left_comm ((uniform A).val _) (clean x),←mul_sum,mul_sub,mul_one,
      sum_sub_distrib,h₀]
    rw [←sum_mul,Dist.total]
    exact le_of_eq (by ring)
  have he := avg_le (uniform A) hx
  rw [mul_avg] at he
  rw [avg_cons]
  exact he

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.fresh_prob

