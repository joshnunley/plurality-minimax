import VoteSparseImpact

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem mean_reward (p : Dist A) (a j k : A) (d : ℝ) (v : A) (n : ℕ) :
    avg p (fun x : Sample A n => reward p a j k d (addVote v x)) =
    (∑ i, worth p j k i * added p n v i) + d * added p n v a := by
  simp only [reward,add_avg,mul_avg]
  congr 1
  simp only [avg,added,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem impact_change (p : Dist A) (a j k : A) (d : ℝ) (n : ℕ) :
    avg p (impact (n:=n) p a j k d) =
    (∑ i, worth p j k i * change (P A (n+1)) p (move j k) i) +
      d * change (P A (n+1)) p (move j k) a := by
  have he (f g : Sample A n → ℝ) :
      avg p (fun x => f x - g x) = avg p f - avg p g := by
    simp only [avg,mul_sub,sum_sub_distrib]
  unfold impact
  rw [mul_avg,he,mean_reward,mean_reward]
  simp only [P,derivative_move,mul_left_comm _ ((n:ℝ)+1),←mul_sum,
    mul_sub (worth p j k _),sum_sub_distrib]
  ring

omit [Nontrivial A] in
theorem restore (p : Dist A) (j k : A) (v : A → ℝ) :
    ∑ i, p.val i * v i = (∑ i, worth p j k i * v i) + (p.val j-p.val k)*v j := by
  rw [←sum_erase_add univ _ (mem_univ j),←sum_erase_add univ (fun i => worth p j k i * v i)
    (mem_univ j)]
  have h : ∑ i ∈ univ.erase j, worth p j k i * v i = ∑ i ∈ univ.erase j, p.val i * v i :=
    sum_congr rfl fun i hi => by simp only [worth,if_neg (mem_erase.mp hi).1]
  rw [h,worth,if_pos rfl]
  ring

theorem derivative_bound (ha : Leads p a) (haj : a ≠ j) (hak : a ≠ k)
    (hd : 0 ≤ d) (hu : d ≤ 1) (hp : p.val k < p.val j) (n : ℕ) :
    (p.val j-p.val k)*(1 - 3*((n:ℝ)+2)^2*p.val a - ((n:ℝ)+2)^4*p.val a^2) ≤
    (∑ i, p.val i * change (P A (n+1+1)) p (move j k) i) +
      d * change (P A (n+1+1)) p (move j k) a := by
  have h := impact_avg ha haj hak hd hu hp.le n
  rw [impact_change] at h
  have hne : j ≠ k := fun e => hp.ne (congrArg p.val e.symm)
  have he := mul_le_mul_of_nonneg_left (own_change ha (Nat.succ_pos n) hne)
    (sub_nonneg.mpr hp.le)
  rw [Nat.cast_succ] at he
  rw [restore p j k]
  have hu' := sub_nonneg.mpr hp.le
  have hx : 0 ≤ (p.val j-p.val k) * ((4*(n:ℝ)+7)*p.val a + ((n:ℝ)+2)^3*p.val a^2) :=
    mul_nonneg hu' (by have := p.nn a;positivity)
  linarith only [h,he,hx]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.derivative_bound

