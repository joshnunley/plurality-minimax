import VotePriceBootstrap

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem half_change (x : Sample A n) (haj : a ≠ j) (hak : a ≠ k) :
    (plurality (addVote j x)).val a - (plurality (addVote k x)).val a ≤ 1/2 := by
  by_cases h : (plurality x).val a ≤ 1/2
  · linarith only [other_vote x haj,h,Dist.nn (plurality (addVote k x)) a]
  have ha : a ∈ winners x := by
    by_contra hh
    rw [loser_zero hh] at h
    norm_num at h
  have hi (i : A) (he : i ≠ a) : count x i < count x a := by
    refine ((win_iff _ _).mp ha i).lt_of_ne ?_
    intro e
    have hm : i ∈ winners x := (win_iff _ _).mpr fun l => ((win_iff _ _).mp ha l).trans_eq e.symm
    exact h (half_tied (u:=count x) he hm ha)
  have hv (i : A) : count (addVote k x) i ≤ count x a := by
    by_cases he : i = a
    · subst i; simp [count_add,hak.symm]
    rw [count_add]
    have hx := hi i he
    split <;> omega
  have hm : a ∈ winners (addVote k x) := by
    apply (win_iff _ _).mpr
    rw [count_add,if_neg hak.symm,zero_add]
    exact hv
  have hs : winners (addVote k x) ⊆ ({a,k}:Finset A) := by
    intro i he
    by_contra hb
    simp only [mem_insert,mem_singleton,not_or] at hb
    have hx := (win_iff _ _).mp he a
    rw [count_add,count_add,if_neg hak.symm,if_neg (Ne.symm hb.2),zero_add,zero_add] at hx
    exact (hi i hb.1).not_ge hx
  have hc : ((winners (addVote k x)).card:ℝ) ≤ 2 := by
    exact_mod_cast (card_le_card hs).trans (by simp [hak] : ({a,k}:Finset A).card ≤ 2)
  have hl : 1/2 ≤ (plurality (addVote k x)).val a := by
    rw [one_div]
    change _ ≤ Force.election (count _) a
    rw [Force.elect_eq _ hm]
    exact inv_anti₀ (Force.best_pos _ hm) hc
  linarith only [hl,dist_le_one (plurality (addVote j x)) a]

def charge (n z : ℕ) : ℝ := (z:ℝ) + ((n:ℝ)/4)*((z:ℝ)*(z-1:ℝ))

theorem charge_bound (x : Sample A n) (haj : a ≠ j) (hak : a ≠ k) :
    (↑(n+1):ℝ) * ((plurality (addVote j x)).val a - (plurality (addVote k x)).val a)
      ≤ charge (n+1) (count x a) := by
  by_cases h : count x a ≤ 1
  · have ht := ticket (Nat.succ_pos n) (addVote j x) a
    rw [count_add,if_neg haj.symm,zero_add] at ht
    have hz := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (n+1)) (Dist.nn (plurality (addVote k x)) a)
    rw [charge]
    rcases (show count x a = 0 ∨ count x a = 1 by omega) with hh|hh <;>
      rw [hh] at ht ⊢ <;> push_cast at ht hz ⊢ <;> linarith only [ht,hz]
  have hh : (2:ℝ) ≤ count x a := by exact_mod_cast (show 2 ≤ count x a by omega)
  have ht : 2 ≤ (count x a:ℝ)*((count x a:ℝ)-1) := by nlinarith
  rw [charge]
  linarith only [
    mul_le_mul_of_nonneg_left (half_change x haj hak) (Nat.cast_nonneg (α:=ℝ) (n+1)),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (n+1)),hh]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.half_change
#print axioms Votes.Phase.Sparse.charge_bound

