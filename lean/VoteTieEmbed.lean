import VoteGapFinish

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem ordinary_response (hp : Profile p a b) :
    (1 ≤ cutoff A n * change (P A n) p (move b a) b) ↔
    p.val b ≤ cutoff A n * Force.score p a b n 0 := by
  have hg : Force.score p a b n 0 = p.val b * change (P A n) p (move b a) b := by
    rw [score_zero]
    unfold gain mean change P
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [←mul_assoc,←equal_tilt hp.2.1 hp.2.2.1,mul_assoc]
    rfl
  rw [hg,mul_left_comm,←mul_le_mul_iff_right₀ hp.2.1,mul_one]

section
variable {B : Type} [Fintype B] [DecidableEq B] [Nontrivial B]

omit [Nontrivial A] [Nontrivial B] in
theorem lift_winners (f : B ↪ A) (hn : 0 < n) (x : Sample B n) :
    winners (f ∘ x) = (winners x).map f := by
  ext i
  by_cases h : ∃ j, f j = i
  · obtain ⟨j,rfl⟩ := h
    simp [winners,lift_count,lift_peak]
  push Not at h
  have hz : count (f ∘ x) i = 0 := by simp [count,h]
  simp [winners,hz,lift_peak,(positive_peak hn x).ne,h]

theorem lift_ordinary (f : B ↪ A) (hn : 0 < n) (q : Dist B) (a b : B) :
    Force.score (liftLaw f q) (f a) (f b) n 0 = Force.score q a b n 0 := by
  rw [Force.score,Force.score,lift_mean]
  apply congrArg (mean q)
  funext x
  rw [lift_count,lift_count,boosted_zero,boosted_zero]
  simp [plurality,lift_winners f hn]

end

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.ordinary_response
#print axioms Votes.Phase.Sparse.lift_ordinary

