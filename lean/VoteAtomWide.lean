import VoteAtomScalar

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

open Real

omit [DecidableEq A] [Nontrivial A] in
theorem residual_le (hp : Profile p a b) : residualMass p b ≤ p.val a := by
  rw [hp.2.2.1]
  have hs : (∑ j ∈ Pack.thin p b, p.val j) ≤ ∑ _ ∈ Pack.thin p b, p.val b :=
    sum_le_sum fun j _ => hp.2.2.2.1 j
  rw [sum_const,nsmul_eq_mul] at hs
  exact hs.trans (mul_le_of_le_one_left hp.2.1.le (by exact_mod_cast hp.2.2.2.2))

theorem wide_binomial (hp : Profile p a b) (hl : 64 ≤ l) (hn : l ≤ n)
    (hs : p.val a ≤ 1/9) : BinCheck p a b n l := by
  let D := (n:ℝ)*cutoff A n/l
  let H := √(1+2*varianceB l (p.val a))
  let r := residualMass p b
  have h₀ : 0 < l := by omega
  have hm : 64 ≤ (l:ℝ) := by exact_mod_cast hl
  have hx : 8 ≤ √(l:ℝ) := by
    nlinarith only [hm,sq_sqrt (Nat.cast_nonneg (α:=ℝ) l),sqrt_nonneg (l:ℝ)]
  have hv : 0 ≤ p.val a := p.nn _
  have hd : 0 < D := div_pos (mul_pos (Nat.cast_pos.mpr (h₀.trans_le hn))
    (cutoff_pos (h₀.trans_le hn))) (Nat.cast_pos.mpr h₀)
  have hr : 0 ≤ r := (residual_bounds hp).1
  have hrv : r ≤ p.val a := residual_le hp
  have hu : 0 ≤ 1-r-p.val a := by linarith only [hs,hrv]
  have he : 1+2*√(l:ℝ)*r ≤ (1-r-p.val a)*H := by
    have hh := scalar_nine hv hs hrv hx
    rw [sq_sqrt (Nat.cast_nonneg l),mul_assoc (2:ℝ) (l:ℝ),mul_assoc (2:ℝ) _ (1-p.val a)] at hh
    exact hh
  have hh : D+2*r ≤ D*(1-r-p.val a)*H := by
    have h₁ : 1 ≤ D*√(l:ℝ) := sample_scale A h₀ hn
    linarith only [mul_le_mul_of_nonneg_left he hd.le,mul_le_mul_of_nonneg_right h₁ hr]
  intro j _
  have hb : 0 ≤ bernoulliAtom l (p.val a) j := by
    refine sum_nonneg fun s _ => ?_
    split
    · exact coeff_nn (sub_nonneg.mpr (dist_le_one p a)) (sub_le_self _ hv) s
    exact le_rfl
  change (D+2*r)*_ ≤ D*(1-r-p.val a)
  apply (mul_le_mul_of_nonneg_right hh hb).trans
  have hm' : bernoulliAtom l (p.val a) j * H ≤ 1 := binomial_atom l j hv (dist_le_one p a)
  linarith only [mul_le_mul_of_nonneg_left hm' (mul_nonneg hd.le hu)]

theorem forced_wide (hp : Profile p a b) (hl : 64 ≤ l) (hn : l ≤ n)
    (hs : p.val a ≤ 1/9) (hd : 1 ≤ cutoff A l * change (P A l) p (move b a) b)
    (t : ℕ) : Enough p a b n l t :=
  enough_from_spread hp (by omega) hn hd
    (bin_spread hp (by omega) (by omega) (wide_binomial hp hl hn hs)) t

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.wide_binomial
#print axioms Votes.Phase.Sparse.forced_wide

