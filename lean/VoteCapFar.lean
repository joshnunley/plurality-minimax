import VoteCapCriterion

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def farPay (i : A) (h : ℕ) (x : Sample A l) :=
  if h < count x i then size A * count x i - l else (0:ℝ)

omit [Nontrivial A] in
theorem far_pay_total (i : A) (l h : ℕ) :
    (∑ x : Sample A l, farPay i h x) = regularVotes i l h := by
  by_cases hh : h ≤ l
  · have he := votes_above i hh
    rw [single_tail_votes,slice_mass_tail] at he
    apply Eq.trans _ (sub_eq_iff_eq_add.mpr (by linarith only [he]) :
      (size A-1)*l*(∑ x : Sample A l, if h < count x i then (1:ℝ) else 0) -
        size A*(∑ x : Sample A l, if h < count x i then ((l:ℝ)-count x i) else 0)
        = regularVotes i l h)
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold farPay
    split <;> ring
  rw [regularVotes,show l-h = 0 by omega,Nat.cast_zero,mul_zero]
  refine sum_eq_zero fun x _ => if_neg ?_
  have hc : count x i ≤ l := (card_filter_le _ _).trans_eq (by simp)
  omega

theorem far_sum (i : A) (l h : ℕ) :
    (∑ x : Sample A l, ∑ j, farPay j h x) =
      (l:ℝ)*(size A-1)*size A^l*countAtom i (l-1) h := by
  have hf (j : A) : regularVotes j l h = regularVotes i l h := by
    simp only [regularVotes,sliceMass,size_others]
  rw [sum_comm]
  simp_rw [far_pay_total]
  rw [sum_congr rfl (fun j _ => hf j)]
  rw [sum_const,card_univ,nsmul_eq_mul,←size]
  by_cases hh : h ≤ l
  · exact atom_erase i hh
  rw [regularVotes,show l-h=0 by omega,Nat.cast_zero,mul_zero,mul_zero]
  have he (x : Sample A (l-1)) : count x i ≠ h := by
    have hc : count x i ≤ l-1 := (card_filter_le _ _).trans_eq (by simp)
    omega
  simp [countAtom,unifMean,he]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.far_pay_total
#print axioms Votes.Phase.Sparse.far_sum

