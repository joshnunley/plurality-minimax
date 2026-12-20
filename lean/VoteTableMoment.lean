import VoteTablePower

open Finset Function
noncomputable section
namespace Votes.Phase.Table
open Votes.Small Votes.Caps
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {k h l m r : ℕ} {x z y : ℝ}

def boxAvg (k r n e : ℕ) :=
  avg fun t => t^e * power (regular k t) r n

theorem power_cont (k r n : ℕ) : Continuous (fun t => power (regular k t) r n) := by
  induction r generalizing n with
  | zero => exact continuous_const
  | succ r ih =>
    simp only [power,times]
    exact continuous_finsetSum _ fun i _ => (box_cont 1 k i).mul (ih (n-i))

theorem lid_mul {t : ℝ} (k h e : ℕ) (v : ℝ) :
    t^e * (lid k t h * v) =
    if h ≤ k then t^(e+if h=k then 1 else 0) * v else 0 := by
  rw [lid]
  split_ifs <;> first | omega | ring

theorem deriv_reg (k i : ℕ) (t : ℝ) :
    derivC (regular k t) i = ((i.factorial:ℝ))⁻¹ * lid k t (i+1:ℕ) := by
  rw [derivC,regular,atom_nat,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,one_pow]
  have hp : (0:ℝ) < i+1 := by positivity
  have hq : 0 < (i.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp

theorem row_step (k r n e : ℕ) :
    ((n:ℝ)+1)*boxAvg k (r+1) (n+1) e =
    (r+1:ℝ) * ∑ i ∈ range (n+1), if i+1 ≤ k then
      ((i.factorial:ℝ))⁻¹ * boxAvg k r (n-i) (e+if i+1=k then 1 else 0) else 0 := by
  let F := fun (i : ℕ) (t : ℝ) => t^e * (derivC (regular k t) i * power (regular k t) r (n-i))
  have hc (i : ℕ) : Continuous (F i) := (continuous_id.pow e).mul
    ((continuous_const.mul (box_cont (k:=k) 1 (i:=((i+1:ℕ):ℤ)))).mul (power_cont _ _ _))
  have he (t : ℝ) : ((n:ℝ)+1) * (t^e * power (regular k t) (r+1) (n+1)) =
      (r+1:ℝ) * ∑ i ∈ range (n+1), F i t := by
    rw [mul_left_comm,←derivC,power_step,times,mul_left_comm,mul_sum _ _ (t^e)]
  rw [boxAvg,←avg_left]
  simp_rw [he]
  rw [avg_left,avg_sum _ F (fun i _ => hc i)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [F,deriv_reg,mul_assoc]
  by_cases hi : i+1 ≤ k
  · rw [if_pos hi,boxAvg,←avg_left]
    apply congrArg avg
    funext t
    rw [mul_left_comm, lid_mul, if_pos hi]
  rw [if_neg hi]
  have hh : ∀ t : ℝ, lid k t (i+1:ℕ) = 0 := by
    intro t
    rw [lid]
    split_ifs <;> first | rfl | omega
  simp only [hh]
  simp [avg]

/-- Average with r identical outside boxes, written as a polynomial in r.
The recursion marks a ballot and its box, decreasing the number of ballots. -/
def U (k : ℕ) (n e : ℕ) (r : ℝ) : ℝ :=
  match n with
  | 0 => ((e:ℝ)+1)⁻¹
  | m+1 => r / ((m:ℝ)+1) * ∑ i ∈ range (m+1), if i+1 ≤ k then
      ((i.factorial:ℝ))⁻¹ * U k (m-i) (e+if i+1=k then 1 else 0) (r-1) else 0
termination_by n
decreasing_by omega

theorem boxAvg_eq (hk : 0 < k) (r n e : ℕ) : boxAvg k r n e = U k n e r := by
  induction n using Nat.strong_induction_on generalizing r e with
  | h n ih =>
    cases n with
    | zero =>
      rw [boxAvg,U]
      simp only [pow_start hk,mul_one,avg_power]
    | succ m =>
      rw [U]
      cases r with
      | zero => simp [boxAvg,power,avg]
      | succ r =>
        rw [Nat.cast_succ,add_sub_cancel_right,div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm,
          row_step]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [ih (m-i) (by omega)]

end Votes.Phase.Table
#print axioms Votes.Phase.Table.boxAvg_eq

