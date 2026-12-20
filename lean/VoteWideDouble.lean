import VoteWidePeak

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

omit [Nontrivial A] in
theorem mark_one (p : Dist A) (a : A) (f : (A → ℕ) → ℝ) (i : Fin (n+1)) :
    avg p (fun x : Sample A (n+1) => (if x i = a then 1 else 0) * f (count x)) =
    p.val a * avg p (fun x : Sample A n => f (count (addVote a x))) := by
  unfold avg
  calc
    _ = ∑ z : A × Sample A n, if z.1 = a then
        p.val a * (mass p.val z.2 * f (count (addVote a z.2))) else 0 := by
      symm
      refine Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => A) i) _ _ fun z => ?_
      change _ = mass p.val (i.insertNth (α:=fun _ => A) z.1 z.2) *
        ((if i.insertNth (α:=fun _ => A) z.1 z.2 i = a then 1 else 0) *
          f (count (i.insertNth (α:=fun _ => A) z.1 z.2)))
      have h : count (i.insertNth (α:=fun _ => A) z.1 z.2) = count (addVote z.1 z.2) :=
        funext fun j => (count_insert i z.1 z.2 j).trans (count_add _ _ _).symm
      conv_rhs => rw [h,mass,←mul_prod_erase _ _ (mem_univ i),erase_mass,Fin.insertNth_apply_same]
      split_ifs with he
      · rw [he,one_mul,mul_assoc]
      simp
    _ = _ := by rw [Fintype.sum_prod_type,sum_comm];simp [mul_sum]

omit [Nontrivial A] in
theorem marked_mean (p : Dist A) (a : A) (f : (A → ℕ) → ℝ) (n : ℕ) :
    avg p (fun x : Sample A (n+1) => (count x a:ℝ) * f (count x)) =
    ((n:ℝ)+1) * (p.val a * avg p (fun x : Sample A n => f (count (addVote a x)))) := by
  simp only [cast_count,sum_mul]
  have he (g : Fin (n+1) → Sample A (n+1) → ℝ) :
      avg p (fun x => ∑ i, g i x) = ∑ i, avg p (g i) := by
    simp only [avg,mul_sum]
    rw [sum_comm]
  rw [he (fun i x => (if x i = a then 1 else 0) * f (count x))]
  simp_rw [mark_one p a f]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]

omit [Nontrivial A] in
theorem marked_pair (p : Dist A) (hne : b ≠ a) (f : (A → ℕ) → ℝ) (n : ℕ) :
    avg p (fun x : Sample A (n+1+1) => (count x a:ℝ) * ((count x b:ℝ)*f (count x))) =
    ((n:ℝ)+2) * ((n:ℝ)+1) * p.val a * p.val b *
      avg p (fun x : Sample A n => f (count (addVote a (addVote b x)))) := by
  have he (x : Sample A (n+1)) : count (addVote a x) = Force.addCount a 1 (count x) :=
    funext fun i => count_add a x i
  rw [marked_mean p a (fun u => (u b:ℝ)*f u)]
  simp_rw [count_add a _ b,if_neg hne.symm,zero_add,he]
  rw [marked_mean p b (fun u => f (Force.addCount a 1 u))]
  rw [Nat.cast_succ]
  ring

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.marked_pair

