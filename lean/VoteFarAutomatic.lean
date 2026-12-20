import VoteFarMoment

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem far_exp (hn : 83 ≤ n) : 3*(n:ℝ)*(17/16)^n ≤ (8/7)^n := by
  induction hn with
  | refl => norm_num
  | @step n hn ih =>
    have hu : 83 ≤ (n:ℝ) := by exact_mod_cast hn
    rw [Nat.cast_succ,pow_succ,pow_succ]
    have hh : 3*((n:ℝ)+1)*(17/16) ≤ 3*(n:ℝ)*(8/7) := by linarith only [hu]
    linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (17/16:ℝ)^n),
      mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 8/7)]

theorem far_exponent (hn : 83 ≤ n) (hl : l ≤ n) (hs : n ≤ 8*(t+1)) :
    (n:ℝ)*(17/16)^l ≤ 3^t := by
  have hh : (8/7:ℝ)^n ≤ 3^(t+1) := by
    apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8/7) hs)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [pow_succ] at hh
  have hi := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 17/16) hl
  linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) n),far_exp hn,hh]

theorem far_globally (e : A) (hm : 32 ≤ Fintype.card A)
    (hn : 83 ≤ n) (hl : l ≤ n) (hs : n ≤ 8*(t+1)) :
    (n:ℝ)*countAtom e l t ≤ 1 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℝ)^t)
  linarith only [mul_le_mul_of_nonneg_left (three_moment e hm l t)
    (Nat.cast_nonneg (α:=ℝ) n),far_exponent hn hl hs]

theorem automatic_far (e : A) [Nontrivial (others e)] (hm : 33 ≤ Fintype.card A)
    (hn : 83 ≤ n) {h : ℕ} (hh : n ≤ 8*(h+1)) : FarAtoms e n h := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (others e))
  refine ⟨i,fun s hs _ => ?_⟩
  have ht := far_globally i (by rw [card_others];omega)
    hn (l:=n-s-1) (by omega) (t:=s-1) (by omega)
  have ha : 0 ≤ countAtom i (n-s-1) (s-1) :=
    sum_nonneg fun _ _ => mul_nonneg (mass_nn _ _) (by dsimp only;split <;> norm_num)
  apply le_trans _ ht
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (cutoff_le_one (by omega))) ha

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.far_exp
#print axioms Votes.Phase.Sparse.far_globally
#print axioms Votes.Phase.Sparse.automatic_far

