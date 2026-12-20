import VoteTableSum

open Finset Function
noncomputable section
namespace Votes.Phase.Table
open Votes.Small Votes.Caps
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {k h l m r : ℕ} {x z y : ℝ}

/-- Exchange two factors of a truncated exponential generating function. -/
theorem exchange_series (f g h : Coefs) :
    times f (times g h) = times g (times f h) := by
  have expand (u v : Coefs) (n : ℕ) : times u (times v h) n =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
        if j+i ≤ n then u i * (v j * h (n-i-j)) else 0 := by
    rw [times]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [times,mul_sum,←sum_filter]
    congr 1
    ext j
    simp only [mem_range,mem_filter];omega
  funext n
  rw [expand,expand,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [add_comm j i,Nat.sub_right_comm,mul_left_comm]

def regular (k : ℕ) (t : ℝ) : Coefs := fun i => atom 1 i * lid k t i
def power (f : Coefs) : ℕ → Coefs
  | 0 => fun i => if i=0 then 1 else 0
  | r+1 => times f (power f r)

theorem power_step (f : Coefs) (r n : ℕ) :
    derivC (power f (r+1)) n = (r+1:ℝ) * times (derivC f) (power f r) n := by
  induction r generalizing n with
  | zero =>
    have hz : derivC (power f 0) = fun _ => 0 := by funext i;simp [power,derivC]
    change derivC (times f (power f 0)) n = _
    rw [times_step,hz]
    simp [times]
  | succ r ih =>
    rw [power,times_step]
    have hx : derivC (power f (r+1)) = fun i => (r+1:ℝ) * times (derivC f) (power f r) i :=
      funext ih
    rw [hx]
    have hm : times f (fun i => (r+1:ℝ)*times (derivC f) (power f r) i) n =
        (r+1:ℝ)*times (derivC f) (power f (r+1)) n := by
      rw [power,exchange_series (derivC f) f]
      simp only [times,mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [hm,Nat.cast_succ]
    ring

theorem pow_start {t : ℝ} (hk : 0 < k) (r : ℕ) : power (regular k t) r 0 = 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [power,times,regular,lid,hk,ih]

omit [Fintype A] [DecidableEq A] [Nontrivial A] in
theorem kernel_power {t : ℝ} (hk : 0 < k) {w : A → ℝ} {L : List A}
    (h : ∀ i ∈ L, w i = 1 ∨ w i = 0) :
    kernel w (cover k t) L = power (regular k t) (L.filter (fun i => decide (w i = 1))).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [kernel,ih (fun i hi => h i (by simp [hi]))]
    rcases h a (by simp) with ha|ha
    · rw [ha]
      simp only [List.filter_cons,ha,decide_true,if_true,List.length_cons,power]
      rfl
    rw [ha]
    simp only [List.filter_cons,ha,zero_ne_one,decide_false,Bool.false_eq_true,if_false]
    funext n
    rw [times,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n))]
    · simp [piece,cover,lid,hk,atom]
    intro i _ hi
    simp [piece,zero_pow hi]

end Votes.Phase.Table
#print axioms Votes.Phase.Table.power_step
#print axioms Votes.Phase.Table.kernel_power

