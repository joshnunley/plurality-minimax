import VoteSupportSlope

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Real intervalIntegral Force

def moment2 (t : ℕ) := ∫ x in (0:ℝ)..1, (1-x^2)^t

theorem moment2_integrable (t : ℕ) :
    IntervalIntegrable (fun x : ℝ => (1-x^2)^t) MeasureTheory.volume 0 1 :=
  ((continuous_const.sub (continuous_id'.pow 2)).pow t).intervalIntegrable _ _

theorem moment2_zero : moment2 0 = 1 := by simp [moment2]

theorem moment2_step (t : ℕ) :
    (2*(t:ℝ)+3)*moment2 (t+1) = (2*(t:ℝ)+2)*moment2 t := by
  let f := fun x : ℝ => x*(1-x^2)^(t+1)
  have hd (x : ℝ) : HasDerivAt f
      ((2*(t:ℝ)+3)*(1-x^2)^(t+1)-(2*(t:ℝ)+2)*(1-x^2)^t) x := by
    have h := (hasDerivAt_id' x).mul (HasDerivAt.pow
      (((hasDerivAt_id' x).pow 2).const_sub 1) (t+1))
    convert! h using 1
    simp only [Pi.pow_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Nat.cast_ofNat,
      pow_succ,pow_zero]
    ring
  have he := integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (((moment2_integrable (t+1)).const_mul _).sub ((moment2_integrable t).const_mul _))
  rw [integral_sub ((moment2_integrable (t+1)).const_mul _)
      ((moment2_integrable t).const_mul _),integral_const_mul,integral_const_mul] at he
  have hz : f 1 - f 0 = 0 := by simp [f]
  rw [hz,sub_eq_zero] at he
  exact he

theorem moment2_pos (t : ℕ) : 0 < moment2 t := by
  induction t with
  | zero => rw [moment2_zero];norm_num
  | succ t ih =>
    exact pos_of_mul_pos_right (by rw [moment2_step];positivity :
      0 < (2*(t:ℝ)+3)*moment2 (t+1)) (by positivity)

theorem slope_integral (hm : Fintype.card A = 2) (n : ℕ) :
    moment2 (n/2) * slope A (n+1) = 1/2 := by
  have hd (x : ℝ) (hx : x ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (response (P A (n+1))) ((1-x^2)^(n/2)*slope A (n+1)) x := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact Binary.response_slope hm hx.1 hx.2 n
  have he := integral_eq_sub_of_hasDerivAt hd ((moment2_integrable (n/2)).mul_const _)
  rw [integral_mul_const,Binary.endpoint (Nat.succ_pos n),response_zero,Binary.half hm] at he
  unfold moment2
  linarith only [he]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.moment2_step
#print axioms Votes.Phase.Sparse.slope_integral

