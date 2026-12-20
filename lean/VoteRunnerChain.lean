import VoteRunnerStep

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [Nontrivial A] in
theorem runner_zero (e : A) {s l : ℕ} (h : extraMass e s l = 0) :
    extraPeak e s l = 0 := by
  have hh := (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=fun y : Sample (others e) l =>
    winExtra e s y) (fun _ _ => extra_nonneg _ _ _)).mp h
  exact sum_eq_zero fun i hi => by rw [hh i hi,zero_mul]

omit [Nontrivial A] in
theorem extraMass_later (e : A) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ n)
    (h : 0 < extraMass e s (n-s)) : 0 < extraMass e t (n-t) := by
  induction hst with
  | refl => exact h
  | @step t _ ih =>
    have hh := ih (by omega)
    rw [show n-t = n-(t+1)+1 by omega] at hh
    exact extraMass_next e hh

omit [Nontrivial A] in
theorem runner_order (e : A) [Nonempty (others e)] {s t : ℕ} (hst : s ≤ t) (ht : t ≤ n) :
    extraPeak e s (n-s) * ((↑(n-t):ℝ)*extraMass e t (n-t)) ≤
    extraPeak e t (n-t) * ((↑(n-s):ℝ)*extraMass e s (n-s)) := by
  rcases (extraMass_nn e s (n-s)).eq_or_lt with hz|hz
  · rw [runner_zero e hz.symm,←hz,mul_zero,zero_mul,mul_zero]
  induction hst with
  | refl => exact le_rfl
  | @step t hst ih =>
    have hp : 0 < (↑(n-t):ℝ)*extraMass e t (n-t) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (extraMass_later e hst (by omega) hz)
    have h₁ := ih (by omega)
    have h₂ : extraPeak e t (n-t) * ((↑(n-(t+1)):ℝ)*extraMass e (t+1) (n-(t+1))) ≤
        extraPeak e (t+1) (n-(t+1)) * ((↑(n-t):ℝ)*extraMass e t (n-t)) := by
      rw [show n-t = n-(t+1)+1 by omega]
      linarith only [runner_step e t (n-(t+1))]
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_right h₁
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (n-(t+1))) (extraMass_nn e (t+1) (n-(t+1)))),
      mul_le_mul_of_nonneg_right h₂
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (n-s)) hz.le)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.runner_order

