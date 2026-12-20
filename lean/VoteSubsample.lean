import VoteDrop

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

variable {l : ℕ}

theorem slope_step (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :
    (n:ℝ)*slope A (n+1) ≤ ((n:ℝ)+1)*slope A n := by
  have h := max_subsample (uniform A) n
  change (n:ℝ) * unifMean (fun x : Sample A (n+1) => (peak x:ℝ)) ≤
    ((n:ℝ)+1) * unifMean (fun x : Sample A n => (peak x:ℝ)) at h
  rw [slope,slope,Nat.cast_succ]
  linarith only [h]

theorem cutoff_step (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (hn : 0 < n) :
    (n:ℝ)*cutoff A n ≤ (↑(n+1):ℝ)*cutoff A (n+1) := by
  rw [cutoff,cutoff,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀
    (slope_pos hn) (slope_pos (Nat.succ_pos n)),Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left (slope_step A n) (sub_nonneg.mpr (u_lt_one A).le)]

theorem cutoff_subsample (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hl : 0 < l) (h : l ≤ n) :
    (l:ℝ)*cutoff A l ≤ (n:ℝ)*cutoff A n := by
  induction h with
  | refl => exact le_rfl
  | step h ih => exact ih.trans (cutoff_step A (hl.trans_le h))

theorem gain_positive (hp : Profile p a b) (s : Fin n → Bool) : 0 ≤ gain p a s b := by
  refine le_trans ?_ (margin hp.2.2.1 hp.1 s)
  exact mul_nonneg (times_nn _) (sum_nonneg fun x _ => mul_nonneg (mass_nn _ x) (Dist.nn _ _))

theorem scale_tie (hp : Profile p a b) (hl : 0 < l) (h : l ≤ n)
    (ht : 1 ≤ cutoff A l * change (P A l) p (move b a) b) :
    (l:ℝ)*p.val b ≤ (n:ℝ)*cutoff A n * gain p a (fun _ : Fin l => false) b := by
  have hg : gain p a (fun _ : Fin l => false) b = p.val b * change (P A l) p (move b a) b := by
    unfold gain mean change P
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [←mul_assoc,←equal_tilt hp.2.1 hp.2.2.1,mul_assoc]
    rfl
  apply le_trans _ (mul_le_mul_of_nonneg_right (cutoff_subsample A hl h) (gain_positive hp _))
  rw [hg]
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg
    (Nat.cast_nonneg (α:=ℝ) l) hp.2.1.le)]

end Votes.Phase.Force
#print axioms Votes.Phase.Force.cutoff_subsample
#print axioms Votes.Phase.Force.scale_tie

