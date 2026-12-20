import VoteFieldWeights

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


theorem leader_mark (n : ℕ) (f : A → (A → ℕ) → ℝ) :
    unifMean (fun x : Sample A (n+1) => ∑ i, (count x i:ℝ)*f i (count x)) =
    ↑(n+1) * u A * unifMean (fun y : Sample A n => ∑ i, f i (count (addVote i y))) := by
  apply mul_left_cancel₀ (pow_ne_zero (n+1) (size_pos A).ne')
  rw [←uniform_total,pow_succ,←mul_assoc, mul_assoc (size A^n),mul_left_comm (size A),
    size_u,mul_one,mul_comm (size A^n),mul_assoc,←uniform_total,sum_comm]
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he (y : Sample A n) : count (addVote i y) = addCount i 1 (count y) :=
    funext (count_add i y)
  simp_rw [he]
  exact mark_sum i (f i) n

omit [Nontrivial A] in
theorem opp_add_same (x : Sample A n) (i : A) :
    oppMax i (count (addVote i x)) = oppMax i (count x) := by
  apply Finset.sup_congr rfl
  intro j hj
  rw [count_add,if_neg (mem_erase.mp hj).1.symm,zero_add]

theorem gap_leader (x : Sample A n) (i : A) (hi : oppMax i (count x) < peak x) :
    winners x = {i} := by
  have hw (j : A) (hj : j ∈ winners x) : j=i := by
    by_contra hn
    have hc : count x j ≤ oppMax i (count x) :=
      le_sup (mem_erase.mpr ⟨hn,mem_univ _⟩)
    exact hi.not_ge (((mem_filter.mp hj).2.symm).trans_le hc)
  obtain ⟨j,hj⟩ := has_winner x
  exact eq_singleton_iff_unique_mem.mpr ⟨hw j hj ▸ hj,hw⟩

theorem gap_unique (x : Sample A n) (i : A) :
    oppMax i (count x) < peak x ↔ winners x = {i} := by
  refine ⟨gap_leader x i, fun h => ?_⟩
  obtain ⟨j,hj⟩ := exists_ne i
  have hn : (univ.erase i).Nonempty := ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩⟩
  obtain ⟨k,hk,he⟩ := exists_mem_eq_sup _ hn (count x)
  rw [oppMax,he]
  exact lt_of_le_of_ne (count_le x k) fun heq =>
    (mem_erase.mp hk).1 (mem_singleton.mp (h ▸
      (show k ∈ winners x from mem_filter.mpr ⟨mem_univ _,heq⟩)))

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.leader_mark
#print axioms Votes.Phase.Sparse.opp_add_same
#print axioms Votes.Phase.Sparse.gap_unique

