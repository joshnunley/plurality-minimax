import VoteDiluteCredit

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


theorem credit_mean (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hn : 2 ≤ n) (hu : (n:ℝ)*u A ≤ 1/4) :
    1 ≤ avg (uniform A) (fun x : Sample A n => tieCredit x) := by
  have h := lone_sparse A hn hu
  have he (x : Sample A n) : tieCredit x = (1 + (-1/2)*loneFlag x) + 1/12*crowd x := by
    unfold tieCredit;ring
  simp_rw [he]
  rw [add_avg,add_avg,mul_avg,mul_avg,const_avg]
  change 6 * avg (uniform A) (fun x : Sample A n => loneFlag x) ≤
    avg (uniform A) (fun x : Sample A n => crowd x) at h
  linarith only [h]

theorem dilute_comparison (x : Sample A n) (hn : 9 ≤ n) (hm : 40 ≤ Fintype.card A)
    (hu : (n:ℝ)*u A ≤ 1/4) {z : ℝ} (hz : 0 ≤ z) (ht : z ≤ 1) :
    diluteCurve z * tieCredit x ≤ diluteWeight A n z * diluteAdv z x := by
  obtain ⟨h₀,h₁⟩ := curve_bounds hz ht
  have hv := sub_nonneg.mpr ht
  have hw := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (u_pos A).le
  have hc : 0 ≤ crowd x := Nat.cast_nonneg _
  have hp := name_gap x hz ht (by omega) hu
  have hq := dilute_prefactor A hm n hz ht
  rw [diluteAdv,mul_left_comm (diluteWeight A n z)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hq (by linarith only [hp,hv])) hc)
  by_cases he : peak x = 1
  · have hh := mul_nonneg hw hv
    have hk : 7/10 * (1-z) ≤
        14/15 * (1+n*u A*(1-z)) * (nameAverage z x-z^(peak x)) := by
      linarith only [hp,mul_nonneg hh (by linarith only [hp,hv] :
        0 ≤ nameAverage z x-z^(peak x))]
    linarith only [mul_le_mul_of_nonneg_left (credit_clean hn x he) h₀,
      mul_le_mul_of_nonneg_left hk hc,mul_le_mul_of_nonneg_left h₁ hc]
  have hh : 2 ≤ peak x := by have := positive_peak (by omega : 0 < n) x;omega
  have hk := curve_lower (a:=nameAverage z x - z^(peak x)) ht hw hu
    (by linarith only [name_average_lower x hz,pow_le_pow_of_le_one hz ht hh])
  linarith only [mul_le_mul_of_nonneg_left (credit_upper x) h₀,mul_le_mul_of_nonneg_left hk hc]

theorem dilute_curve (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hn : 9 ≤ n) (hm : 40 ≤ Fintype.card A) (hu : (n:ℝ)*u A ≤ 1/4)
    {z : ℝ} (hz : 0 ≤ z) (ht : z ≤ 1) :
    diluteCurve z ≤ diluteWeight A n z * unifMean (fun x : Sample A n => diluteAdv z x) := by
  have h := avg_le (uniform A) (fun x => dilute_comparison x hn hm hu hz ht)
  rw [mul_avg,mul_avg] at h
  exact (le_mul_of_one_le_right (curve_bounds hz ht).1 (credit_mean A (by omega) hu)).trans h

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.credit_mean
#print axioms Votes.Phase.Sparse.dilute_comparison
#print axioms Votes.Phase.Sparse.dilute_curve

