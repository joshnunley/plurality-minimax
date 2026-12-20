import VoteExtend
import VoteAverage
import VoteTies

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

def priority (x : Sample A n) (i : A) (t : ℝ) :=
  ∏ a ∈ univ.erase i, lid (count x i) t (count x a)

theorem lid_cont (k : ℕ) (x : ℤ) : Continuous (fun t => lid k t x) := by
  simp only [lid]
  split_ifs <;> first | exact continuous_const | exact continuous_id

theorem priority_cont (x : Sample A n) (i : A) : Continuous (priority x i) := by
  unfold priority
  exact continuous_finsetProd _ fun a _ => lid_cont _ _

theorem priority_top {x : Sample A n} {i : A} (hi : i ∈ winners x) (t : ℝ) :
    priority x i t = t ^ ((winners x).erase i).card := by
  have hx : count x i = peak x := (mem_filter.mp hi).2
  have hs : ((univ.erase i).filter (fun j => count x j = count x i)) = (winners x).erase i := by
    ext j;simp [winners,hx]
  rw [priority,←hs,← prod_const,prod_filter]
  refine prod_congr rfl fun j _ => ?_
  have h := (win_iff _ _).mp hi j
  simp only [lid]
  split_ifs <;> first | rfl | omega

theorem priority_out {x : Sample A n} {i : A} (hi : i ∉ winners x) (t : ℝ) :
    priority x i t = 0 := by
  rw [win_iff] at hi
  push Not at hi
  obtain ⟨a,ha⟩ := hi
  have hai : a ≠ i := fun he => ha.ne (congrArg (count x) he.symm)
  refine prod_eq_zero (mem_erase.mpr ⟨hai,mem_univ _⟩) ?_
  simp only [lid]
  split_ifs <;> first | rfl | omega

variable [Nonempty A]

theorem plurality_avg (x : Sample A n) (i : A) :
    (plurality x).val i = avg (priority x i) := by
  by_cases hi : i ∈ winners x
  · have h := card_erase_add_one hi
    rw [show priority x i = fun t => t ^ ((winners x).erase i).card from funext (priority_top hi)]
    rw [avg_power,← Nat.cast_succ,Nat.succ_eq_add_one,h]
    simp [plurality,hi]
  rw [loser_zero hi,show priority x i = fun _ => 0 from funext (priority_out hi)]
  simp [avg]

def rest (i j : A) := (univ.erase i).erase j

omit [Nonempty A] in
theorem rest_comm (i j : A) : rest i j = rest j i := by
  ext a;simp [rest,and_comm]

omit [Nonempty A] in
theorem rest_iff {i j a : A} : a ∈ rest i j ↔ a ≠ j ∧ a ≠ i := by simp [rest]

def outside (x : Sample A n) (i j : A) (k : ℕ) (t : ℝ) :=
  ∏ a ∈ rest i j, lid k t (count x a)

omit [Nonempty A] in
theorem outside_cont (x : Sample A n) (i j : A) (k : ℕ) : Continuous (outside x i j k) := by
  unfold outside
  exact continuous_finsetProd _ fun a _ => lid_cont _ _

omit [Nonempty A] in
theorem priority_diff (x : Sample A n) {i j : A} (hj : j ≠ i) (t : ℝ) :
    priority x i t - priority (addVote j x) i t =
    (lid (count x i) t (count x j) - lid (count x i) t ((count x j:ℤ)+1)) *
      outside x i j (count x i) t := by
  have h (y : Sample A (n+1)) : priority y i t =
      lid (count y i) t (count y j) * outside y i j (count y i) t :=
    (mul_prod_erase _ _ (mem_erase.mpr ⟨hj,mem_univ _⟩)).symm
  have h' : priority x i t = lid (count x i) t (count x j) * outside x i j (count x i) t :=
    (mul_prod_erase _ _ (mem_erase.mpr ⟨hj,mem_univ _⟩)).symm
  have he : outside (addVote j x) i j (count x i) t = outside x i j (count x i) t := by
    exact prod_congr rfl fun a ha => by simp [count_add,(rest_iff.mp ha).1.symm]
  rw [h,h',count_add,count_add,if_pos rfl,if_neg hj,zero_add,he,add_comm 1,Nat.cast_succ,sub_mul]

end Votes.Caps
#print axioms Votes.Caps.plurality_avg
#print axioms Votes.Caps.priority_diff

