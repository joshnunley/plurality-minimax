import VoteTieLabels

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

/-- Sum of gaps to regular opponents, averaged over the draw of
the winning name. The weak name is e. -/
def regPrize (e : A) (x : Sample A n) :=
  ((size A - 1)*peak x - (n-(count x e:ℝ))) * (1 - (plurality x).val e)

theorem reg_column (e j : A) (x : Sample A n) :
    (∑ i ∈ univ.erase e, regGap i j x) =
    ((size A - 1)*peak x - (n-(count x e:ℝ))) * (plurality x).val j := by
  simp only [regGap,←sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,reg_card]
  rw [reg_sum e (fun i => (count x i:ℝ)),count_total]
  by_cases h : (plurality x).val j = 0
  · simp [h]
  rw [plurality_top _ _ h]

theorem reg_prize (e : A) (x : Sample A n) :
    (∑ j ∈ univ.erase e, ∑ i ∈ univ.erase e, regGap i j x) = regPrize e x := by
  simp_rw [reg_column]
  rw [←mul_sum,reg_sum e (plurality x).val,Dist.total,regPrize]

theorem reg_identity (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (n : ℕ) (f : ℕ → ℝ) :
    (size A - 1)*(size A - 2) * gapSum a b e n f =
    ∑ x : Sample A n, f (count x e) * regPrize e x := by
  rw [←reg_average hab hea heb]
  simp_rw [←reg_prize,mul_sum]
  unfold gapSum
  rw [sum_comm (s:=univ) (t:=univ.erase e)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]

def netPrize (e : A) (x : Sample A n) :=
  n * cutoff A n * regPrize e x - (size A - 2) * (n-(count x e:ℝ))

theorem prize_identity (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (n : ℕ) (f : ℕ → ℝ) :
    (size A - 2) * (∑ x : Sample A n, f (count x e) * tieWord a b e x) =
    ∑ x : Sample A n, f (count x e) * netPrize e x := by
  simp only [tieWord,netPrize,mul_sub (f _),sum_sub_distrib,mul_sub (size A - 2) (∑ _x, _)]
  have h := reg_identity hab hea heb n f
  unfold gapSum regGap at h
  simp only [mul_left_comm (f _) ((n:ℝ)*(size A-1)*cutoff A n),
    mul_left_comm (f _) ((n:ℝ)*cutoff A n),mul_left_comm (f _) (size A-2),←mul_sum]
  rw [←h]
  simp only [mul_sub (f _),sum_sub_distrib]
  ring

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.reg_identity
#print axioms Votes.Phase.Sparse.prize_identity

