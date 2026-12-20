import VoteTieCriterion

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

/-- A sufficient condition for paying the full cost of forcing
any number of ballots from the size of the residual alone. -/
theorem budget_of_size (hp : Profile p a b) (hn : 0 < n)
    (h : ((n:ℝ)*(cutoff A n)^2 + 2 + cutoff A n)*residualMass p b ≤ 1) :
    Budget p b n := by
  have hr := (residual_bounds hp).1
  have hd := (cutoff_pos (A:=A) hn).le
  unfold Budget
  rcases hr.eq_or_lt with he|he
  · rw [←he];simp
  linarith only [h,sq_pos_of_pos he,mul_nonneg hd (sq_nonneg (residualMass p b))]

theorem only_large_residual (hp : Profile p a b) (hn : 0 < n) (h : ¬Budget p b n) :
    1 < ((n:ℝ)*(cutoff A n)^2 + 2 + cutoff A n)*residualMass p b ∧
    1 < ((n:ℝ)+3)*residualMass p b := by
  have hv := lt_of_not_ge (mt (budget_of_size hp hn) h)
  refine ⟨hv,hv.trans_le ?_⟩
  apply mul_le_mul_of_nonneg_right _ (residual_bounds hp).1
  have hu := cutoff_le_one (A:=A) hn
  have hl := mul_self_le_mul_self (cutoff_pos hn).le hu
  linarith only [hu,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n)]

def regulars (p : Dist A) (b : A) : Finset A := univ.filter (fun j => p.val j = p.val b)

theorem residual_card (hp : Profile p a b) (hn : 0 < n) (h : ¬Budget p b n) :
    (regulars p b).card < n + 2 := by
  obtain ⟨_,h₀⟩ := only_large_residual hp hn h
  have hh : residualMass p b ≤ p.val b := by
    have hs : (∑ j ∈ Pack.thin p b, p.val j) ≤ ∑ _ ∈ Pack.thin p b, p.val b :=
      sum_le_sum fun j _ => hp.2.2.2.1 j
    rw [sum_const,nsmul_eq_mul] at hs
    exact hs.trans (mul_le_of_le_one_left hp.2.1.le (by exact_mod_cast hp.2.2.2.2))
  have hdis : Disjoint (regulars p b) (Pack.thin p b) := by
    rw [disjoint_left]
    exact fun i hi he => (Pack.thin_iff.mp he).2.ne (mem_filter.mp hi).2
  have hs := sum_le_sum_of_subset_of_nonneg (subset_univ (regulars p b ∪ Pack.thin p b))
    (f:=p.val) (fun i _ _ => p.nn i)
  have he : ∑ i ∈ regulars p b, p.val i = (regulars p b).card * p.val b := by
    rw [sum_congr rfl (fun i (hi : i ∈ regulars p b) =>
      show p.val i = p.val b from (mem_filter.mp hi).2),sum_const,nsmul_eq_mul]
  rw [sum_union hdis,he,p.total] at hs
  change _ + residualMass p b ≤ 1 at hs
  by_contra! hz
  have hu : (n:ℝ)+2 ≤ (regulars p b).card := by exact_mod_cast hz
  linarith only [h₀,hs,mul_le_mul hu hh (residual_bounds hp).1
    (Nat.cast_nonneg (α:=ℝ) (regulars p b).card)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.budget_of_size
#print axioms Votes.Phase.Sparse.only_large_residual
#print axioms Votes.Phase.Sparse.residual_card

