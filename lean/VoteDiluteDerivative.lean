import VoteDiluteAdvantage

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


def diluteGain (e : A) (n : ℕ) (z : ℝ) :=
  -((size A - 1)^2) * diluteMean e (n+1) z

theorem dilute_gain_deriv (e : A) (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt (diluteGain e n)
      (↑(n+1) * (diluteWeight A n z *
        unifMean (fun x : Sample A n => diluteAdv z x))) z := by
  have hp := dilute_pos A hz
  have hd : HasDerivAt (fun w => size A - 1 + w) 1 z :=
    (hasDerivAt_id' z).const_add _
  have hh := ((dilute_derivative e n z).div (hd.pow (n+1))
    (pow_ne_zero (n+1) hp.ne')).const_mul (-((size A - 1)^2))
  convert! hh using 1
  simp only [Pi.pow_apply,Nat.add_sub_cancel,mul_one,diluteWeight]
  rw [div_mul_eq_mul_div, mul_assoc ((size A-1)^2),←dilute_identity]
  rw [pow_succ (size A-1+z) (n+1),pow_succ (size A-1+z) n]
  field_simp
  ring

theorem dilute_gain_change (e : A) [Nontrivial (others e)] (n : ℕ) :
    diluteGain e n 1 - diluteGain e n 0 =
      (size A - 1)^2 * (maxMean (uniform (others e)) (n+1) - maxMean (uniform A) (n+1)) := by
  have hh : 0 < size A - 1 := (size_others e) ▸ size_pos (others e)
  rw [diluteGain,diluteGain,diluteMean,diluteMean,dilute_one,dilute_zero,add_zero,
    sub_add_cancel,size_others,mul_div_cancel_left₀ _ (pow_ne_zero _ (size_pos A).ne'),
    mul_div_cancel_left₀ _ (pow_ne_zero _ hh.ne')]
  ring

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.dilute_gain_deriv
#print axioms Votes.Phase.Sparse.dilute_gain_change

