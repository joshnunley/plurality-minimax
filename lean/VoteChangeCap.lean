import VoteLinearBootstrap

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem leader_change_large (p : Dist A) (haj : a ≠ j) (hak : a ≠ k) (hp : p.val k ≤ p.val j)
    (hs : countScale n (p.val a) ≤ 5/4) :
    -(105/64)*(p.val j-p.val k) ≤ change (P A (n+1+1)) p (move j k) a := by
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
  have hg : ((n:ℝ)+1)*avg p (fun x : Sample A n => charge (n+1+1) (count x a)) ≤ 105/64 := by
    linarith only [charge_avg p a n,hs,mul_self_le_mul_self h₀ hs]
  have hm : change (P A (n+1+1)) p (move j k) a = avg p f := by
    rw [P,derivative_move]
    simp only [f,avg,added,Nat.cast_succ,mul_sub,sum_sub_distrib]
    congr 1 <;> rw [mul_sum] <;> exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hm]
  linarith only [(neg_le_abs _).trans h,mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hp)]

theorem share_cap (hn : 7 ≤ n) (hx : 0 ≤ x) (hs : countScale n x ≤ 5/4) :
    x ≤ 1/44 ∧ (↑(n+1+1):ℝ)*((↑(n+1+1):ℝ)-1)*x ≤ 2 := by
  have h : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 56 ≤ (n:ℝ)*(n+1) := by nlinarith
  have hr : ((n:ℝ)+1+1)*((n:ℝ)+1) ≤ 3/2*(n:ℝ)*(n+1) := by nlinarith
  unfold countScale at hs
  push_cast
  constructor <;> linarith only [hs,mul_le_mul_of_nonneg_right hl hx,mul_le_mul_of_nonneg_right hr hx]

theorem win_cap (hn : 7 ≤ n) (hs : countScale n (p.val a) ≤ 5/4) :
    law (P A (n+1+1)) p.val a ≤ 1/10 := by
  obtain ⟨h₁,h₂⟩ := share_cap hn (p.nn a) hs
  have ht := avg_le p (fun x : Sample A (n+1+1) => ticket (Nat.succ_pos (n+1)) x a)
  rw [mul_avg,add_avg,count_mean,mul_avg,count_pair] at ht
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.succ_pos (n+1)) : (0:ℝ)< ↑(n+1+1))
  refine ht.trans ?_
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (p.nn a)]

theorem strong_rival_large (hn : 7 ≤ n) (hs : countScale n (p.val a) ≤ 5/4)
    (h : Pack.second p a j) :
    9/10*p.val j ≤ law (P A (n+1+1)) p.val j := by
  let Q := law (P A (n+1+1)) p.val
  have hc : Q a ≤ 1/10 := win_cap hn hs
  have hh := sum_le_sum (s:=univ.erase a) (fun i hi =>
    relative_law p (h i (mem_erase.mp hi).1) (show 0 < n+1+1 by omega))
  have he : (∑ i ∈ univ.erase a, Q i) = 1-Q a := by
    rw [eq_sub_iff_add_eq,sum_erase_add _ _ (mem_univ _),sum_law _ _ p.total]
  have hp : (∑ i ∈ univ.erase a, p.val i) = 1-p.val a := by
    rw [eq_sub_iff_add_eq,sum_erase_add _ _ (mem_univ _),Dist.total]
  rw [←mul_sum,←sum_mul,hp] at hh
  change p.val j * (∑ i ∈ univ.erase a, Q i) ≤ (1-p.val a)*Q j at hh
  rw [he] at hh
  change _ ≤ Q j
  have hj : 0 ≤ Q j := law_nn _ _ _
  linarith only [hh,mul_nonneg (p.nn a) hj,mul_le_mul_of_nonneg_left hc (p.nn j)]

theorem strong_gap_large (hn : 7 ≤ n) (hs : countScale n (p.val a) ≤ 5/4)
    (h : Pack.second p a j) (hp : p.val k < p.val j) :
    (9/10)*(p.val j-p.val k) ≤ law (P A (n+1+1)) p.val j - law (P A (n+1+1)) p.val k := by
  apply le_of_mul_le_mul_left _ ((p.nn k).trans_lt hp)
  linarith only [relative_law p hp.le (show 0<n+1+1 by omega),
    mul_le_mul_of_nonneg_right (strong_rival_large hn hs h) (sub_nonneg.mpr hp.le)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.leader_change_large
#print axioms Votes.Phase.Sparse.strong_gap_large

