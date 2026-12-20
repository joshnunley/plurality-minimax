import VoteDilutePeak

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


def diluteWord (e : A) (z : ℝ) (x : Sample A n) :=
  z^(count x e) * (crowd x - size A * (if count x e = peak x then 1 else 0))

omit [Nontrivial A] in
theorem dilute_point (x : Sample A n) (e : A) (z : ℝ) :
    (∑ j, z^(count (addVote j x) e) * (peak (addVote j x):ℝ))
       - (size A - 1 + z) * (z^(count x e) * (peak (addVote e x):ℝ)) =
      diluteWord e z x := by
  have he (j : A) : z^(count (addVote j x) e) * (peak (addVote j x):ℝ) =
      z^(count x e) * (peak (addVote j x):ℝ) +
      if j=e then (z-1)*z^(count x e) * (peak (addVote e x):ℝ) else 0 := by
    rw [count_add]
    by_cases h : j=e
    · subst j;rw [if_pos rfl,if_pos rfl,pow_add,pow_one]; ring
    rw [if_neg h,if_neg h,zero_add,add_zero]
  have hh : (∑ j, (peak (addVote j x):ℝ)) = crowd x + size A * peak x := by
    simp only [peak_add_exact,Nat.cast_add,apply_ite Nat.cast,Nat.cast_zero,Nat.cast_one,
      sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul,card_univ]
    rfl
  simp_rw [he]
  rw [sum_add_distrib,←mul_sum,hh,sum_ite_eq',if_pos (mem_univ _),diluteWord,
    peak_add_exact,Nat.cast_add,apply_ite Nat.cast,Nat.cast_zero,Nat.cast_one]
  ring

omit [Nontrivial A] in
theorem dilute_step (e : A) (n : ℕ) (z : ℝ) :
    dilutePeak e (n+1) z - (size A - 1 + z) * diluteHead e n z =
      ∑ x : Sample A n, diluteWord e z x := by
  unfold dilutePeak diluteHead
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)) _,Fintype.sum_prod_type,
    sum_comm,mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun x _ => dilute_point x e z

omit [Nontrivial A] in
theorem dilute_permute (e i : A) (n : ℕ) (z : ℝ) :
    ∑ x : Sample A n, diluteWord i z x = ∑ x : Sample A n, diluteWord e z x := by
  let π := Equiv.swap i e
  have hi : π i = e := Equiv.swap_apply_left _ _
  refine Fintype.sum_equiv (label π) _ _ fun x => ?_
  rw [←hi]
  simp only [diluteWord,crowd,count_label,peak_label,card_label]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.dilute_step
#print axioms Votes.Phase.Sparse.dilute_permute

