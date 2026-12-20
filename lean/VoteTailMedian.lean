import VoteTailSymmetry

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem upper_plus (k : ℝ) (hk : 1 ≤ k) (n h : ℕ) :
    upperPoly k n h 1 ≤ (k+1)^n := by
  rw [←bin_constant k 1 n]
  unfold upperPoly binSum
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ ?_
  · dsimp only; split <;> norm_num
  exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hk) _)

theorem upper_zero (e : A) (n h : ℕ) :
    upperPoly (size (others e)) n h 0 = size A^n * countTail e n h := by
  rw [←mass_above,above,sum_filter,upperPoly,binSum]
  refine sum_congr rfl fun j _ => ?_
  simp [binWeight,sliceMass,mul_ite]

theorem count_median (e : A) {h : ℕ} (hh : h < n)
    (hl : n ≤ Fintype.card A * h) : countTail e n h ≤ 1/2 := by
  cases n with
  | zero => omega
  | succ n =>
    let k := Fintype.card (others e)
    have hc : k+1 = Fintype.card A := by
      have := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial A)
      unfold k
      rw [card_others];omega
    have hk : 1 ≤ k := by
      have := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial A)
      omega
    rw [←hc,Nat.add_mul,one_mul] at hl
    have ht := upper_opposite hk (n:=n) (h:=h) (by omega) (by omega)
    have he : (k:ℝ)+1 = size A := by unfold size;exact_mod_cast hc
    have hm := upper_plus k (by exact_mod_cast hk) (n+1) h
    rw [he] at hm
    rw [upper_minus,add_zero] at ht
    have hv : (k:ℝ) = size (others e) := rfl
    have hu := ht.trans hm
    rw [hv,upper_zero] at hu
    apply le_of_mul_le_mul_left _ (pow_pos (size_pos A) (n+1))
    linarith only [hu]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.upper_zero
#print axioms Votes.Phase.Sparse.count_median

