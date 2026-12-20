import VoteFieldCrowd

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


def crowdMean (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :=
  unifMean (fun x : Sample A n => crowd x)

theorem crowd_head (hn : 0 < n) (x : Sample A n) :
    (1 - (n:ℝ)*u A) * crowd x ≤ ∑ j, (uniform A).val j * crowd (addVote j x) := by
  have h (j : A) :
      crowd x - (if count x j = peak x then (1:ℝ) else 0) * crowd x ≤ crowd (addVote j x) := by
    simpa only [ite_mul,one_mul,zero_mul,sub_ite,sub_self,sub_zero] using crowd_lower x j
  apply le_trans _ (sum_le_sum (s:=univ)
    (fun j _ => mul_le_mul_of_nonneg_left (h j) ((uniform A).nn j)))
  change _ ≤ ∑ j, u A * (crowd x - (if count x j = peak x then (1:ℝ) else 0) * crowd x)
  rw [←mul_sum,sum_sub_distrib,←sum_mul,sum_boole,sum_const,nsmul_eq_mul,card_univ,
    ←size,mul_sub,←mul_assoc,mul_comm (u A),size_u,one_mul]
  change _ ≤ crowd x - u A * (crowd x * crowd x)
  have hc : 0 ≤ crowd x := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (crowd_le hn x) (u_pos A).le) hc]

theorem crowd_step (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (hn : 0 < n) :
    (1 - (n:ℝ)*u A) * crowdMean A n ≤ crowdMean A (n+1) := by
  have h := avg_le (uniform A) (crowd_head hn)
  unfold addVote at h
  rw [mul_avg,←avg_cons (uniform A) (fun x : Sample A (n+1) => crowd x)] at h
  exact h

theorem lone_sparse (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hn : 2 ≤ n) (hu : (n:ℝ)*u A ≤ 1/4) :
    6 * unifMean (fun x : Sample A n => loneFlag x) ≤ crowdMean A n := by
  cases n with
  | zero => omega
  | succ n =>
    have hp : 0 ≤ crowdMean A n :=
      sum_nonneg fun _ _ => mul_nonneg (mass_nn _ _) (Nat.cast_nonneg _)
    have hl := avg_le (uniform A) (lone_two hn)
    rw [mul_avg] at hl
    change 2 * unifMean (fun x : Sample A (n+1) => loneFlag x) ≤
      unifMean (fun x : Sample A (n+1) => loneScore x) at hl
    rw [lone_identity,extraLeaders,add_sub_cancel] at hl
    change _ ≤ ↑(n+1) * u A * crowdMean A n at hl
    have hh := mul_le_mul_of_nonneg_right hu hp
    rw [Nat.cast_succ] at hl hh
    linarith only [hh,hl,mul_nonneg (u_pos A).le hp,crowd_step A (by omega : 0 < n)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.crowd_head
#print axioms Votes.Phase.Sparse.crowd_step
#print axioms Votes.Phase.Sparse.lone_sparse

