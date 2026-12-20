import VoteLostWeight

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def Enough (p : Dist A) (a b : A) (n l t : ℕ) :=
  p.val b * l * compareAt p a b l t ≤ (n:ℝ) * cutoff A n * Force.score p a b l t

theorem lost_small (hp : Profile p a b) (hl : 0 < l) (hn : l ≤ n)
    (ht : t * cutoff A l ≤ 1-residualMass p b)
    (hd : 1 ≤ cutoff A l * change (P A l) p (move b a) b) :
    Enough p a b n l t := by
  have h₁ := loss_lb hp hl t
  have h₂ := mul_le_mul_of_nonneg_right ht
    (sub_nonneg.mpr (chance_le p hp.1 l t))
  have h₃ := mul_le_mul_of_nonneg_left (lost_score p hp.1 l t)
    (cutoff_pos (A:=A) hl).le
  have h₄ := scale_tie hp hl (le_refl l) hd
  rw [←score_zero] at h₄
  have he : cutoff A l * (Force.score p a b l 0 - Force.score p a b l t) ≤
      p.val b * (1-compareAt p a b l t) := by linarith only [h₁,h₂,h₃]
  have h₅ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) l)
  have hc : 0 ≤ Force.score p a b l t := (mul_nonneg (Nat.cast_nonneg _)
    (chance_nn p a l t b)).trans (kept_score p hp.1 l t)
  have hw := mul_le_mul_of_nonneg_right (cutoff_subsample A hl hn) hc
  unfold Enough
  linarith only [h₄,h₅,hw]

omit [Nontrivial A] in
theorem residual_bounds (hp : Profile p a b) :
    0 ≤ residualMass p b ∧ residualMass p b ≤ 1/3 := by
  refine ⟨sum_nonneg fun j _ => p.nn j,?_⟩
  rcases (Nat.le_one_iff_eq_zero_or_eq_one.mp hp.2.2.2.2) with he|he
  · simp [residualMass,card_eq_zero.mp he]
  obtain ⟨j,hj⟩ := card_eq_one.mp he
  have hj' : j ∈ Pack.thin p b := by simp [hj]
  have hjb := (Pack.thin_iff.mp hj').2
  have hja : j ≠ a := fun h => hjb.ne ((congrArg p.val h).trans hp.2.2.1)
  have hbj : b ≠ j := fun h => hjb.ne (congrArg p.val h.symm)
  have hsum := sum_le_sum_of_subset_of_nonneg (subset_univ ({a,b,j}:Finset A))
    (f:=p.val) (fun i _ _ => p.nn i)
  rw [p.total,sum_insert (by simp [hp.1,hja.symm]),sum_insert
    (by simp [hbj]),sum_singleton] at hsum
  rw [residualMass,hj,sum_singleton]
  linarith only [hsum,hjb,hp.2.2.1]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.lost_small
#print axioms Votes.Phase.Sparse.residual_bounds

