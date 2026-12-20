import VoteSquareField

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

/-- A lower bound for the unforced win chance multiplier.
The residual name is the only place where a share can be spent
without obtaining the same chance of winning as b. -/
theorem regular_start (hp : Profile p a b) (hl : 0 < l) :
    (1-residualMass p b)*chance p a l 0 b ≤ p.val b := by
  have hs := loss_lb hp hl (l+1)
  have he := automatic p hp.1 (Nat.lt_succ_self l)
  have hz : chance p a l (l+1) b = 0 := by
    have hh : chance p a l (l+1) a ≤ 1 :=
      (single_le_sum (f:=chance p a l (l+1)) (fun j _ => chance_nn _ _ _ _ _)
        (mem_univ a)).trans_eq (total_chance p a l (l+1))
    unfold compareAt at he
    linarith only [he,hh,chance_nn p a l (l+1) b]
  rwa [he,hz,sub_zero,sub_zero,mul_one] at hs

/-- Even if forcing votes changes the relative odds, the full
derivative requirement can lose at most the residual share. -/
theorem fraction_paid (hp : Profile p a b) (hl : 0 < l) (hn : l ≤ n)
    (ht : 1 ≤ cutoff A l * change (P A l) p (move b a) b) (t : ℕ) :
    (1-residualMass p b)*l*(p.val b*compareAt p a b l t) ≤
      n*cutoff A n*Force.score p a b l t := by
  have hd := scale_tie hp hl hn ht
  rw [←score_zero] at hd
  have hr : 0 ≤ 1-residualMass p b := by linarith only [(residual_bounds hp).2]
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (cutoff_pos (A:=A) (hl.trans_le hn)).le
  have hh := tilted_score p hp.1 l t
  have hw := chance_nn p a l t b
  have hv := (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hw).trans (kept_score p hp.1 l t)
  apply le_of_mul_le_mul_right _ hp.2.1
  have hv₁ := mul_le_mul_of_nonneg_left (price_compare hp hl t)
    (mul_nonneg (mul_nonneg hr (Nat.cast_nonneg (α:=ℝ) l)) hp.2.1.le)
  have hv₂ := mul_le_mul_of_nonneg_right hd (mul_nonneg hr hw)
  have hv₃ := mul_le_mul_of_nonneg_left hh (mul_nonneg hr h)
  have hv₄ := mul_le_mul_of_nonneg_left (regular_start hp hl) (mul_nonneg h hv)
  linarith only [hv₁,hv₂,hv₃,hv₄]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.regular_start
#print axioms Votes.Phase.Sparse.fraction_paid

