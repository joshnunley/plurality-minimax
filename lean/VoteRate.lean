import VoteFlow
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {n : ℕ}

def rate (p : Dist A) (n : ℕ) (i j : A) :=
  pivot p n i j - ∑ l, p.val l * pivot p n l j

def pairRate (p : Dist A) (n : ℕ) (i j : A) :=
  (1-p.val i) * pivot p n i j + p.val j * pivot p n j i

theorem rate_eq (p : Dist A) (i j : A) :
    rate p n i j = pairRate p n i j +
    ∑ l ∈ univ.erase i, (p.val j * pivot p n j l - p.val l * pivot p n l j) := by
  rw [rate, pairRate, sum_sub_distrib, ← mul_sum, ← sum_erase_add _ (fun l => p.val l * pivot p n l j) (mem_univ i)]
  have h := pivot_total (n := n) p j
  rw [← sum_erase_add _ _ (mem_univ i)] at h
  rw [show ∑ l ∈ univ.erase i, pivot p n j l = -pivot p n j i by linarith only [h]]
  ring

theorem strong_rate (p : Dist A) {a i : A} (ha : ∀ j, j ≠ i → p.val j ≤ p.val a) :
    pairRate p n i a ≤ rate p n i a := by
  rw [rate_eq]
  exact le_add_of_nonneg_right (sum_nonneg fun l hl =>
    sub_nonneg.mpr (flow p (ha l (mem_erase.mp hl).1)))

theorem weak_rate (hn : 0 < n) (p : Dist A) {h i : A}
    (hh : ∀ j, j ≠ i → 0 < p.val j → p.val h ≤ p.val j) :
    rate p n i h ≤ pairRate p n i h := by
  rw [rate_eq]
  refine add_le_of_nonpos_right (sum_nonpos fun l hl => sub_nonpos.mpr ?_)
  rcases (p.nn l).eq_or_lt with he|he
  · by_cases e : l = h
    · subst l; exact le_rfl
    rw [loss_absent hn p e he.symm, ← he,mul_zero,zero_mul]
  exact flow p (hh l (mem_erase.mp hl).1 he)

theorem rate_sum (p : Dist A) (i : A) : ∑ j, rate p n i j = 0 := by
  simp only [rate, sum_sub_distrib, pivot_total]
  rw [sum_comm]
  simp only [← mul_sum, pivot_total,mul_zero,sum_const_zero,sub_zero]

theorem total_pairs (p : Dist A) (i : A) :
    ∑ j ∈ univ.erase i, pairRate p n i j = -rate p n i i := by
  rw [← add_left_inj (pairRate p n i i),sum_erase_add _ _ (mem_univ i)]
  simp only [pairRate,rate,sum_add_distrib,← mul_sum,pivot_total]
  ring

theorem pure_change (p : Dist A) (i j : A) :
    change (plurality (n := n+1)) p (toward p i) j = -(n+1:ℝ) * rate p n i j := by
  rw [change_toward]
  simp only [pivot_change, mul_left_comm (p.val _) (n+1:ℝ),← mul_sum,
    mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul,rate]
  ring

end Votes.Phase
#print axioms Votes.Phase.total_pairs
#print axioms Votes.Phase.pure_change
