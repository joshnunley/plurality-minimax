import VoteFieldMargin

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


def loneFlag (x : Sample A n) : ℝ := if (winners x).card = 1 then 1 else 0

theorem margin_zero (x : Sample A n) :
    (∑ e, marginEvent e 0 x) = loneFlag x := by
  have he (e : A) : oppMax e (count x) + 0 < count x e ↔ winners x = {e} := by
    rw [←gap_unique]
    have := gap_involves x e
    have := count_le x e
    omega
  simp only [marginEvent,he]
  by_cases hw : (winners x).card = 1
  · obtain ⟨i,hi⟩ := card_eq_one.mp hw
    simp [hi,loneFlag]
  have hh (i : A) : winners x ≠ {i} := fun h => hw (h ▸ card_singleton _)
  simp [hh,loneFlag,hw]

theorem height_lone (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :
    maxMean (uniform A) n * unifMean (fun x : Sample A n => loneFlag x) ≤ loneMean A n := by
  have hh := peak_positive_sum univ
    (fun e (x : Sample A n) => marginEvent e 0 x) (fun e _ => margin_correlation e n 0)
  have he (x : Sample A n) : (peak x:ℝ) * loneFlag x = loneScore x := by
    simp [loneFlag,loneScore,mul_ite]
  unfold PeakPositive at hh
  simp only [margin_zero,he] at hh
  exact hh

theorem many_le_extra (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :
    1 - unifMean (fun x : Sample A n => loneFlag x) ≤ extraLeaders A n := by
  have hw (x : Sample A n) : (2:ℝ) ≤ loneFlag x + (winners x).card := by
    have hp := card_pos.mpr (has_winner x)
    unfold loneFlag
    split
    · next he => rw [he];norm_num
    rw [zero_add]
    exact_mod_cast (by omega : 2 ≤ (winners x).card)
  have hh := avg_le (uniform A) hw
  rw [add_avg,const_avg] at hh
  change 1 - avg (uniform A) (fun x : Sample A n => loneFlag x) ≤
    avg (uniform A) (fun x : Sample A n => ((winners x).card:ℝ)) - 1
  linarith only [hh]

theorem tie_cost (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :
    maxMean (uniform A) n - loneMean A n ≤ maxMean (uniform A) n * extraLeaders A n := by
  have hp : 0 ≤ maxMean (uniform A) n :=
    sum_nonneg fun _ _ => mul_nonneg (mass_nn _ _) (Nat.cast_nonneg _)
  linarith only [height_lone A n,mul_le_mul_of_nonneg_left (many_le_extra A n) hp]

theorem field_tie_bound (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (hn : 0 < n) :
    slope A n ≤ n*u A*extraLeaders A (n-1) + maxMean (uniform A) n * extraLeaders A n := by
  cases n with
  | zero => omega
  | succ n =>
    have h := tie_cost A (n+1)
    rw [loneMean,lone_identity] at h
    change maxMean (uniform A) (n+1) - ↑(n+1)*u A ≤ _
    rw [Nat.add_sub_cancel]
    linarith only [h]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.height_lone
#print axioms Votes.Phase.Sparse.tie_cost
#print axioms Votes.Phase.Sparse.field_tie_bound

