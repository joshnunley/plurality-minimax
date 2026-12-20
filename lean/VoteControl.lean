import VoteFourth
import VoteCertificate
open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] {n : ℕ}

namespace Poll

theorem weighted (p : Dist A) (c : ℝ) {f : A → ℝ} (hf : ∀ i, f i ≤ c) :
    ∑ i, p.val i * f i ≤ c := by
  apply (sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (hf i) (p.nn i))).trans_eq
  rw [← sum_mul,p.total,one_mul]

theorem tangent (z t : ℝ) : 4*t^3*z ≤ z^4+3*t^4 := by
  have h : 0 ≤ (z-t)^2*((z+t)^2+2*t^2) := by positivity
  linarith only [h]

theorem reward (p : Dist A) (R : Rule A n) :
    avg p (fun x => ∑ j, (R x).val j * p.val j) = welfare R p := by
  simp only [avg,welfare,law,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  ring

variable [DecidableEq A]

theorem count_mean (p : Dist A) (i : A) (n : ℕ) :
    avg (n:=n) p (fun x => (count x i:ℝ)) = n*p.val i := by
  have h := mean_zero p i n
  simp only [avg,err,mul_sub,sum_sub_distrib,← sum_mul,sum_mass _ p.total,one_mul] at h
  exact sub_eq_zero.mp h

theorem winner_gap (p : Dist A) {R : Rule A n} (hr : top R) (i : A) :
    n * (p.val i - welfare R p) ≤ avg p (fun x => ∑ j, (R x).val j * err p j x) := by
  have he (x : Sample A n) :
      ∑ j, (R x).val j * err p j x =
      (peak x:ℝ) + (-(n:ℝ)) * ∑ j, (R x).val j * p.val j := by
    have h := (selected_eq_iff R x).mpr (hr x)
    unfold selected at h
    simp only [err,mul_sub,sum_sub_distrib,h,neg_mul,← sub_eq_add_neg]
    rw [mul_sum]
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    ring
  simp_rw [he]
  rw [add_avg,mul_avg,reward]
  have h := avg_le (n:=n) (f:=fun x => (count x i:ℝ)) (g:=fun x => (peak x:ℝ))
    p (fun x => Nat.cast_le.mpr (count_le x i))
  rw [count_mean] at h
  linarith only [h]

theorem selected_control (p : Dist A) {R : Rule A n} (hr : top R)
    (i : A) {a t : ℝ} (ha : ∀ j, p.val j ≤ a) (ht : 0 < t)
    (hb : n+3*n^2*a ≤ t^4) : n * (p.val i - welfare R p) ≤ t := by
  apply (winner_gap p hr i).trans
  have h (x : Sample A n) :
      4*t^3*(∑ j, (R x).val j * err p j x) ≤ (∑ j, (err p j x)^4)+3*t^4 := by
    rw [mul_sum]
    refine le_trans ?_ (weighted (R x) _ (f:=fun j => 4*t^3*err p j x) ?_)
    · exact le_of_eq (sum_congr rfl fun _ _ => by ring)
    intro j
    apply (tangent (err p j x) t).trans
    apply add_le_add_left
    exact single_le_sum (f:=fun k => (err p k x)^4) (fun k _ => by positivity) (mem_univ j)
  have hx := avg_le p h
  rw [mul_avg,add_avg,const_avg] at hx
  apply le_of_mul_le_mul_left _ (show 0 < 4*t^3 by positivity)
  linarith only [hx,fourth_sum p n ha,hb]

end Poll
end Votes
#print axioms Votes.Poll.selected_control
