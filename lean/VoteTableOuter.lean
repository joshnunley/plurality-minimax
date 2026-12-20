import VoteTableMoment

open Finset Function
noncomputable section
namespace Votes.Phase.Table
open Votes.Small Votes.Caps
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {k h l m r : ℕ} {x z y : ℝ}

def outer (k l e : ℕ) (r z : ℝ) : ℝ :=
  ∑ j ∈ range (l+1), if j ≤ k then
    z^j / (j.factorial:ℝ) * U k (l-j) (e+if j=k then 1 else 0) r else 0

def coef (n k h : ℕ) (r z : ℝ) : ℝ :=
  if 0 < k ∧ h ≤ k ∧ k+h ≤ n then
    (n.factorial:ℝ) / (k.factorial * (h.factorial:ℝ)) *
      outer k (n-k-h) (if h=k then 1 else 0) r z else 0

omit [DecidableEq A] [Fintype A] [Nontrivial A] in
theorem outer_eq {w : A → ℝ} {L : List A} (j : A) (hk : 0 < k)
    (h : ∀ i ∈ L, w i = 1 ∨ w i = 0) (l e : ℕ) :
    avg (fun t => t^e * kernel w (cover k t) (j::L) l) =
    outer k l e (L.filter (fun i => decide (w i = 1))).length (w j) := by
  let r := (L.filter (fun i => decide (w i = 1))).length
  let F := fun (i : ℕ) (t : ℝ) => t^e * (box (w j) k t i * power (regular k t) r (l-i))
  have hc (i : ℕ) : Continuous (F i) := (continuous_id.pow e).mul
    ((box_cont (w j) k i).mul (power_cont _ _ _))
  simp only [kernel,kernel_power hk h,times,mul_sum]
  change avg (fun t => ∑ i ∈ range (l+1), F i t) = _
  rw [outer,avg_sum _ F (fun i _ => hc i)]
  refine sum_congr rfl fun i _ => ?_
  simp only [F,box,atom_nat,mul_assoc]
  by_cases hi : i ≤ k
  · rw [if_pos hi,←boxAvg_eq hk,boxAvg,←avg_left]
    apply congrArg avg
    funext t
    rw [mul_left_comm,lid_mul,if_pos hi]
  rw [if_neg hi]
  have hh : ∀ t : ℝ, lid k t i = 0 := by
    intro t
    rw [lid]
    split_ifs <;> first | rfl | omega
  simp only [hh]
  simp [avg]

end Votes.Phase.Table
#print axioms Votes.Phase.Table.outer_eq

