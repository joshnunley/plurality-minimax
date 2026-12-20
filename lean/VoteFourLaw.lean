import VoteFourCounts
import VoteFourMarked
import VoteControl
import VoteVariance
open Finset Function
noncomputable section
namespace Votes
namespace Four
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

open Poll

theorem correction (p : Dist A) (i : A) :
    avg (n:=3) p (fun x => (count x i:ℝ) - count x i * ((count x i:ℝ)-1)/3) =
      3*p.val i-2*p.val i^2 := by
  have he (x : Sample A 3) : (count x i:ℝ) - count x i * ((count x i:ℝ)-1)/3 =
      (4/3-2*p.val i)*count x i+(-1/3)*(err p i x)^2+3*p.val i^2 := by
    unfold err;push_cast;ring
  simp_rw [he]
  rw [add_avg,add_avg,mul_avg,mul_avg,const_avg,count_mean,err_second]
  push_cast
  ring

def chance (p : Dist A) := avg p unique3
def inc (b : ℝ) := 3*b-2*b^2

variable [Nonempty A]

theorem four_law (p : Dist A) (i : A) :
    law (plurality (n:=4)) p.val i = p.val i * (chance p + inc (p.val i)) := by
  rw [mark (n:=3),mul_left_comm]
  congr 1
  norm_num only [Nat.cast_ofNat, Nat.cast_one, show (3:ℝ)+1 = 4 by norm_num]
  rw [mul_sum,chance,inc,← correction p i,← add_avg,avg]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm, inserted]

omit [DecidableEq A] [Nonempty A] in
theorem inc_order {a b : ℝ} (hab : a ≤ b) (ht : a+b ≤ 1) :
    inc a ≤ inc b := by
  unfold inc
  linarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 3-2*(a+b) by linarith)]

omit [Nonempty A] in
theorem ordered (p : Dist A) (i j : A) (h : p.val i ≤ p.val j) : inc (p.val i) ≤ inc (p.val j) := by
  by_cases he : i = j
  · rw [he]
  apply inc_order h
  have ht := sum_le_sum_of_subset_of_nonneg (f:=p.val) (subset_univ ({i,j} : Finset A))
    (fun _ _ _ => p.nn _)
  rwa [sum_insert (by simp [he]),sum_singleton,p.total] at ht

theorem normalized (p : Dist A) : chance p + 3*squares p - 2*(∑ j, p.val j^3) = 1 := by
  have ht := sum_law (plurality (n:=4) (A:=A)) p.val p.total
  have he (j : A) : law (plurality (n:=4)) p.val j =
      chance p*p.val j+3*p.val j^2-2*p.val j^3 := by rw [four_law,inc];ring
  simp_rw [he] at ht
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,p.total,mul_one] at ht
  exact ht

end Four
end Votes
#print axioms Votes.Four.four_law
#print axioms Votes.Four.normalized
