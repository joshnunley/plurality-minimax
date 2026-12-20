import VoteFieldPair

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


def pairMean (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :=
  2 * maxMean (uniform A) n - gapMean A n

theorem pair_expectation (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :
    mean (uniform A) (fun x : Sample A n => 2 * (peak x:ℝ) - topGap x) =
    pairMean A n := by
  simp only [pairMean,maxMean,mean,gapMean,unifMean,mul_sub,sum_sub_distrib,
    mul_left_comm _ (2:ℝ),←mul_sum]

theorem drop_pair_mean (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :
    (n:ℝ) * pairMean A (n+1) ≤ ↑(n+1) * pairMean A n := by
  let f := fun x : Sample A n => 2 * (peak x:ℝ) - topGap x
  calc
    _ ≤ ∑ x : Sample A (n+1), mass (uniform A).val x * ∑ k, f (dropOne k x) := by
      rw [←pair_expectation,mean,mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (drop_pair_sum x) (mass_nn _ x)
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      have h (k : Fin (n+1)) :
          ∑ x, mass (uniform A).val x * f (dropOne k x) = pairMean A n :=
        (mean_drop _ k f).trans (pair_expectation A n)
      simp_rw [h]
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem field_lone_step (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :
    unifMean (fun x : Sample A (n+1) => loneScore x) =
      ↑(n+1) * (maxMean (uniform A) (n+1) - maxMean (uniform A) n) := by
  rw [lone_identity,←field_increment, mul_assoc,mul_add,mul_one,←mul_assoc,
    mul_comm (u A),size_u,one_mul]
  congr 1
  change u A + ((maxMean (uniform A) (n+1) - ↑(n+1)*u A) -
    (maxMean (uniform A) n - ↑n*u A)) = _
  rw [Nat.cast_succ]
  ring

theorem drop_margin_mean (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :
    ↑(n+1) * gapMean A n ≤ (n:ℝ) * gapMean A (n+1) +
      2 * (maxMean (uniform A) (n+1) - unifMean (fun x : Sample A (n+1) => loneScore x)) := by
  have h := drop_pair_mean A n
  unfold pairMean at h
  rw [field_lone_step]
  rw [Nat.cast_succ] at h ⊢
  linarith only [h]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.drop_pair_mean
#print axioms Votes.Phase.Sparse.field_lone_step
#print axioms Votes.Phase.Sparse.drop_margin_mean

