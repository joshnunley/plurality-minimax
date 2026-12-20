import VotePeakTangent

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem price_compare (hp : Profile p a b) (hl : 0 < l) (t : ℕ) :
    p.val b * compareAt p a b l t ≤ chance p a l t b := by
  have h₁ := sum_le_sum (s:=univ.erase a)
    (fun j hj => relative_forced p hp.1 (mem_erase.mp hj).1.symm (hp.2.2.2.1 j) hl t)
  have h₂ : (∑ j ∈ univ.erase a, chance p a l t j) = 1-chance p a l t a := by
    rw [eq_sub_iff_add_eq,sum_erase_add _ _ (mem_univ a),total_chance]
  have h₃ : (∑ j ∈ univ.erase a, p.val j) = 1-p.val b := by
    rw [←hp.2.2.1,eq_sub_iff_add_eq,sum_erase_add _ _ (mem_univ a),Dist.total]
  rw [←mul_sum,←sum_mul,h₂,h₃] at h₁
  rw [compareAt]
  linarith only [h₁]

theorem forced_large (hp : Profile p a b) (hl : 0 < l) (hn : l ≤ n)
    (ht : (l:ℝ) ≤ n*cutoff A n*t) :
    p.val b*l*compareAt p a b l t ≤
      n*cutoff A n*Force.score p a b l t := by
  have h₁ := mul_le_mul_of_nonneg_left (kept_score p hp.1 l t)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (cutoff_pos (A:=A) (hl.trans_le hn)).le)
  have h₂ := mul_le_mul_of_nonneg_left (price_compare hp hl t) (Nat.cast_nonneg (α:=ℝ) l)
  have h₃ := mul_le_mul_of_nonneg_right ht (chance_nn p a l t b)
  linarith only [h₁,h₂,h₃]

theorem large_block (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hl : 0 < l) (hn : l ≤ n) (ht : l ≤ t^2) :
    (l:ℝ) ≤ n*cutoff A n*t := by
  have h₁ := mul_le_mul_of_nonneg_right (cutoff_subsample A hl hn) (Nat.cast_nonneg (α:=ℝ) t)
  have h₂ := mul_le_mul_of_nonneg_left (cutoff_square A hl ht) (Nat.cast_nonneg (α:=ℝ) l)
  linarith only [h₁,h₂]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.price_compare
#print axioms Votes.Phase.Sparse.forced_large
#print axioms Votes.Phase.Sparse.large_block

