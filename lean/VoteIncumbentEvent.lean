import VoteScoreParts

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type}

theorem ways_cap_zero (p : A → ℝ) (S : List A) (t : ℝ) {x : ℤ} (hx : 0 < x) :
    ways p S 0 t x = 0 := by
  induction S generalizing x with
  | nil => exact if_neg hx.ne'
  | cons a S ih =>
    change conv (box (p a) 0 t) (ways p S 0 t) x = 0
    rw [conv_eq (box_support _ _ _)]
    refine sum_eq_zero fun i hi => ?_
    have hi' := (mem_Icc.mp hi).2
    rw [ih (show 0 < x-i by omega),mul_zero]

theorem score_zero (p : A → ℝ) (S : List A) {n : ℕ} (hn : 0 < n) (x y : ℝ) :
    y^0 * scoreC p S n x 0 = 0 := by
  have he : tieRow p S 0 (residual n 0) = fun _ => 0 := by
    funext t
    rw [tieRow,ways_cap_zero p S t (show 0 < residual n 0 by unfold residual;omega),mul_zero]
  simp [scoreC_eq,C,D_zero,he,avg]

namespace Boxes
variable (q : Boxes A) {x z y r : ℝ} {j a : A}

theorem event_value (hn : 0 < q.n) (hj : 0 < q.p j) (hy : y * q.p j = r⁻¹) (hx : 0 < x) :
    event q.p (j::q.S) q.n y x = q.value r (q.p j)⁻¹ x := by
  rw [event_score _ _ _ _ hx,sum_pos_indices _ (score_zero _ _ hn _ _)]
  exact sum_congr rfl fun k hk => q.score_parts hj (Nat.lt_succ_of_le (mem_Icc.mp hk).2) hy x

theorem incumbent_event (hn : 0 < q.n) (ha : q.p a = 1) (hj : q.p j = r⁻¹)
    (hr : 1 ≤ r) (hx : 1 ≤ x) (hz : x ≤ z) :
    event q.p (j::q.S) q.n (q.p a) x * event q.p (a::q.S) q.n (q.p j) z ≤
    event q.p (a::q.S) q.n (q.p j) x * event q.p (j::q.S) q.n (q.p a) z := by
  have h₁ : q.p a * q.p j = r⁻¹ := by rw [ha,one_mul,hj]
  have h₂ := (mul_comm (q.p j) (q.p a)).trans h₁
  have hj' : 0 < q.p j := hj.symm ▸ inv_pos.mpr (zero_lt_one.trans_le hr)
  have ha' : 0 < q.p a := zero_lt_one.trans_eq ha.symm
  have hx' := zero_lt_one.trans_le hx
  have hz' := hx'.trans_le hz
  rw [q.event_value hn hj' h₁ hx',q.event_value hn ha' h₂ hz',
    q.event_value hn ha' h₂ hx',q.event_value hn hj' h₁ hz',hj,ha,inv_inv,inv_one]
  exact q.value_cross hx hr hz
end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.incumbent_event

