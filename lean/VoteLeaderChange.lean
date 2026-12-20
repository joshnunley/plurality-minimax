import VoteHalfTurn

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

def countScale (n : ℕ) (x : ℝ) := (n:ℝ)*((n:ℝ)+1)*x

omit [Nontrivial A] in
theorem charge_avg (p : Dist A) (a : A) (n : ℕ) :
    ((n:ℝ)+1) * avg p (fun x : Sample A n => charge (n+1+1) (count x a)) ≤
      countScale n (p.val a) + (countScale n (p.val a))^2/4 := by
  simp only [charge,add_avg,mul_avg,count_mean,count_pair,Nat.cast_succ,countScale]
  have hh : 0 ≤ (n:ℝ)*((n:ℝ)+1)*p.val a^2 := by positivity
  linarith only [hh]

theorem leader_change (p : Dist A) (haj : a ≠ j) (hak : a ≠ k) (hp : p.val k ≤ p.val j)
    (hs : countScale n (p.val a) ≤ 1) :
    -(5/4)*(p.val j-p.val k) ≤ change (P A (n+1+1)) p (move j k) a := by
  let f (x : Sample A (n+1)) := (↑(n+1+1):ℝ) *
    ((plurality (addVote j x)).val a - (plurality (addVote k x)).val a)
  have hf (x : Sample A (n+1)) : f (label (Equiv.swap j k) x) = -f x := by
    have h (v : A) := plurality_label (Equiv.swap j k) (addVote v x) a
    have he := h j
    have he' := h k
    rw [label_add,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne haj hak] at he
    rw [label_add,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne haj hak] at he'
    unfold f
    rw [he,he']
    ring
  have hb (x : Sample A (n+1)) : |f x| ≤ charge (n+1+1) (count x a) := by
    rw [abs_le]
    exact ⟨by unfold f;linarith only [charge_bound x hak haj],charge_bound x haj hak⟩
  have he : avg (pull p (Equiv.swap j k)) f = -avg p f := by
    rw [avg,avg,←sum_neg_distrib]
    exact Fintype.sum_equiv (label (Equiv.swap j k)) _ _ fun x => by
      rw [mass_label,hf,mul_neg,neg_neg]
  have h := variation p haj hak hp f (charge (n+1+1)) hb
  rw [he] at h
  have h₀ : 0 ≤ countScale n (p.val a) := by
    unfold countScale
    have := p.nn a
    positivity
  have hg : ((n:ℝ)+1)*avg p (fun x : Sample A n => charge (n+1+1) (count x a)) ≤ 5/4 := by
    linarith only [charge_avg p a n,hs,mul_self_le_mul_self h₀ hs]
  have hm : change (P A (n+1+1)) p (move j k) a = avg p f := by
    rw [P,derivative_move]
    simp only [f,avg,added,Nat.cast_succ,mul_sub,sum_sub_distrib]
    congr 1 <;> rw [mul_sum] <;> exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hm]
  linarith only [(neg_le_abs _).trans h,mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hp)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.charge_avg
#print axioms Votes.Phase.Sparse.leader_change

