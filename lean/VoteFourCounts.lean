import VoteTriple
import VoteMarked
open Finset Function
noncomputable section
namespace Votes
namespace Four
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

theorem max_one (x : Sample A n) (h : peak x = 1) : (winners x).card = n := by
  have he (a : A) : count x a = if a ∈ winners x then 1 else 0 := by
    have ha := count_le x a
    simp only [winners,mem_filter,mem_univ,true_and,h]
    split <;> omega
  have ht : ∑ a, count x a = n := by exact_mod_cast count_total x
  simp_rw [he] at ht
  simpa using ht

theorem pair_count_bound (x : Sample A n) {i j : A} (h : i ≠ j) :
    count x i + count x j ≤ n := by
  have ht : ∑ a, count x a = n := by exact_mod_cast count_total x
  have he := sum_le_sum_of_subset (f:=count x) (subset_univ ({i,j} : Finset A))
  rwa [sum_insert (by simp [h]),sum_singleton,ht] at he

theorem two_pairs (x : Sample A 4) {i j : A} (h : i ≠ j) (hi : count x i = 2)
    (hj : count x j = 2) : winners x = {i,j} := by
  apply exact_winners x _ 2 (insert_nonempty _ _)
  · simp [hi,hj]
  intro k hk
  simp only [mem_insert,mem_singleton,not_or] at hk
  have ht : ∑ a, count x a = 4 := by exact_mod_cast count_total x
  have he := sum_le_sum_of_subset (f:=count x) (subset_univ ({k,i,j} : Finset A))
  rw [sum_insert (by simp [hk]),sum_insert (by simp [h]),sum_singleton,ht] at he
  omega

variable [Nonempty A]

def unique3 (x : Sample A 3) : ℝ := if peak x = 1 then 1 else 0

theorem inserted (x : Sample A 3) (i : A) :
    4*((plurality (addVote i x)).val i / (1+(count x i:ℝ))) =
      unique3 x + ((count x i:ℝ) - count x i * ((count x i:ℝ)-1)/3) := by
  have hi : count (addVote i x) i = 1 + count x i := by simp [count_add]
  have ho (j : A) (h : j ≠ i) : count (addVote i x) j = count x j := by
    simp only [count_add,if_neg h.symm,zero_add]
  have hp := positive_peak (by decide) x
  have hc : count x i ≤ 3 := by
    have ht : ∑ a, count x a = 3 := by exact_mod_cast count_total x
    exact (single_le_sum (f:=count x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq ht
  have hm := count_le x i
  by_cases h : peak x = 1
  · have he (j : A) (hj : j ≠ i) : count (addVote i x) j ≤ 1 :=
      (ho j hj).le.trans ((count_le x j).trans_eq h)
    by_cases hz : count x i = 0
    · have hm' : peak (addVote i x) = 1 := by
        apply le_antisymm
        · apply Finset.sup_le
          intro j _
          by_cases hj : j = i
          · rw [hj,hi,hz]
          exact he j hj
        exact le_trans (by omega : 1 ≤ count (addVote i x) i) (count_le _ _)
      have hw : i ∈ winners (addVote i x) := by simp [winners,hm',hi,hz]
      rw [plurality]
      simp only [if_pos hw,max_one _ hm',unique3,if_pos h,hz]
      norm_num
    have hz' : count x i = 1 := by omega
    have hw : winners (addVote i x) = {i} := by
      apply exact_winners _ _ 2 (singleton_nonempty _)
      · simp [hi,hz']
      intro j hj
      simp only [mem_singleton] at hj
      exact Nat.lt_succ_of_le (he j hj)
    rw [singleton_winner _ _ hw]
    norm_num [pure,hz',unique3,h]
  obtain ⟨j,hj⟩ := has_winner x
  simp only [winners,mem_filter,mem_univ,true_and] at hj
  by_cases hz : count x i = 0
  · have hn : j ≠ i := by rintro rfl;omega
    have hl : (plurality (addVote i x)).val i = 0 := by
      by_contra hne
      have h' := plurality_top _ _ hne
      have ha := count_le (addVote i x) j
      rw [ho j hn] at ha
      omega
    norm_num [hl,hz,unique3,h]
  by_cases h1 : count x i = 1
  · have hn : j ≠ i := by rintro rfl;omega
    have hq := pair_count_bound x hn
    have hw := two_pairs (addVote i x) hn (by rw [ho j hn];omega) (by omega)
    norm_num [plurality,hw,hn,h1,unique3,h]
  have hw := majority (addVote i x) i (by omega)
  rw [singleton_winner _ _ hw]
  rcases (show count x i = 2 ∨ count x i = 3 by omega) with he|he <;>
    norm_num [pure,he,unique3,h]

end Four
end Votes
#print axioms Votes.Four.inserted
