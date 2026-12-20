import VoteRunnerBounds

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

/-- A comparison of two upper-tail probabilities after clearing
denominators. No inequalities on the individual derivative coefficients
above the uniform mean are assumed. -/
def RunnerBound (e : A) (n h : ℕ) :=
  let T := whole n (sliceMass e n)
  let U := whole n (rivalMass e n)
  let V := whole n (regularVotes e n)
  let t := above n h (sliceMass e n)
  let u := above n h (rivalMass e n)
  let v := above n h (regularVotes e n)
  (size A - 2)*U*(V*t - T*v) ≤
    n * cutoff A n * whole n (rivalExcess e n) * (T*u - U*t)

theorem runner_suffices (e : A) [Nontrivial (others e)] (hn : 2 ≤ n) (h : ℕ)
    (hb : RunnerBound e n h) :
    (∑ x : Sample A n, if h < count x e then netPrize e x else 0) ≤ 0 := by
  have hn' : 0 < n := by omega
  have he := net_balance hn' e
  rw [net_tail_eq]
  simp only [sliceNet,sum_sub_distrib,←mul_sum] at he ⊢
  exact tail_algebra (mul_nonneg (Nat.cast_nonneg _) (cutoff_pos hn').le)
    (sample_count_pos e n) (rival_count_pos e hn) he
    (base_tail e n h) (runner_tail e n h) hb

theorem runner_test (hn : 2 ≤ n) (hm : 3 ≤ Fintype.card A)
    (hd : Adjacent A n) (ht : ∀ (e : A) (h : ℕ), n < Fintype.card A*h → 2*h < n →
      RunnerBound e n h) : CountTest A n := by
  apply count_region (by omega) hm hd
  intro e h hl hu
  have : Nontrivial (others e) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_others];omega)
  exact runner_suffices e hn h (ht e h hl hu)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.runner_suffices
#print axioms Votes.Phase.Sparse.runner_test

