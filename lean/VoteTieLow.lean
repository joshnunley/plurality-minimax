import VoteTieRest

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem low_prize (e : A) [Nontrivial (others e)] {s : ℕ} (hs : size (others e) * s ≤ l)
    (y : Sample (others e) l) :
    netAt e (l+s) (joinCounts e s y) =
    (↑(l+s):ℝ)*cutoff A (l+s) * (size (others e)*peak y - l)
      - (size (others e)-1)*l := by
  have hk := size_pos (others e)
  have hp : (l:ℝ) ≤ size (others e) * peak y := by
    have hh := mul_le_mul_of_nonneg_left (mean_le_peak y) hk.le
    rw [mul_left_comm, size_u, mul_one] at hh
    exact hh
  have hl : s ≤ peak y := by
    exact_mod_cast le_of_mul_le_mul_left (hs.trans hp) hk
  rw [netAt,joinCounts_self,joinCounts_max,max_eq_right hl,Nat.cast_add,add_sub_cancel_right,
    show size A - 2 = size (others e) - 1 by rw [size_others];ring,←size_others]
  rcases hl.eq_or_lt with h|h
  · rw [h] at hs
    rw [hs.antisymm hp,sub_self,zero_mul]
  have hw : e ∉ best (joinCounts e s y) := by
    intro he
    have hi := (mem_filter.mp he).2
    rw [joinCounts_self,joinCounts_max,max_eq_right hl] at hi
    exact h.ne hi
  rw [elect_zero _ hw,sub_zero,mul_one]

theorem uniform_excess (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hl : 0 < l) :
    cutoff A l * (∑ y : Sample A l, (size A * peak y - l)) =
      ∑ _y : Sample A l, (size A - 1) := by
  have hu (x : Sample A l) : mass (uniform A).val x = (u A)^l := by
    simp [mass,uniform]
  have ht := sum_mass (n:=l) _ (uniform A).total
  simp only [hu] at ht
  have h : cutoff A l * (size A * slope A l) = size A - 1 := by
    rw [mul_left_comm,cutoff,div_mul_cancel₀ _ (slope_pos hl).ne',mul_sub,mul_one,size_u]
  have hz : size A * slope A l =
      u A ^ l * ∑ y : Sample A l, (size A * peak y - l) := by
    rw [slope,unifMean,mul_sub,mul_left_comm (size A) (l:ℝ),size_u,mul_one]
    simp only [hu]
    rw [sum_sub_distrib,mul_sub,←mul_sum,←mul_sum,mul_left_comm (size A)]
    congr 1
    rw [mul_sum,←sum_mul,ht,one_mul]
  rw [hz] at h
  apply mul_left_cancel₀ (pow_ne_zero l (u_pos A).ne')
  rw [mul_left_comm,h,mul_sum]
  simp only [←sum_mul,ht,one_mul]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.low_prize
#print axioms Votes.Phase.Sparse.uniform_excess

