import VoteVariance
open Finset Function
noncomputable section
namespace Votes
namespace Rival
variable {A : Type} [Fintype A] {n : ℕ}

def Ordered (p : Dist A) (q : A → ℝ) :=
  ∃ g : A → ℝ, (∀ i, q i = p.val i * g i) ∧ ∀ i j, p.val i ≤ p.val j → g i ≤ g j

theorem covariance {p : Dist A} {q : A → ℝ} (ho : Ordered p q) (s : Finset A) :
    (∑ i ∈ s, p.val i ^ 2) * (∑ j ∈ s, q j) ≤
      (∑ i ∈ s, p.val i) * (∑ j ∈ s, p.val j * q j) := by
  obtain ⟨g,hg,hm⟩ := ho
  have h (i j : A) :
      p.val i ^ 2 * q j + q i * p.val j ^ 2 ≤
      p.val i * (p.val j * q j) + (p.val i * q i) * p.val j := by
    have hp : 0 ≤ (p.val i - p.val j) * (g i-g j) := by
      rcases le_total (p.val i) (p.val j) with he|he
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he) (sub_nonpos.mpr (hm i j he))
      exact mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr (hm j i he))
    rw [hg,hg]
    linarith only [mul_nonneg (mul_nonneg (p.nn i) (p.nn j)) hp]
  have ht := sum_le_sum (s:=s) fun i _ => sum_le_sum (s:=s) fun j _ => h i j
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at ht
  linarith only [ht]

theorem benefit {R : Rule A n} {p : Dist A} (ho : Ordered p (law R p.val)) :
    squares p ≤ welfare R p := by
  have ht := covariance ho univ
  rw [sum_law _ _ p.total,p.total,mul_one,one_mul] at ht
  exact ht

variable [DecidableEq A]
theorem other_benefit {R : Rule A n} {p : Dist A} (ho : Ordered p (law R p.val))
    (i : A) {b : ℝ} (hb : squares p = p.val i^2+(1-p.val i)*b) (hi : p.val i < 1) :
    p.val i * law R p.val i + b*(1 - law R p.val i) ≤ welfare R p := by
  have ht := covariance ho (univ.erase i)
  rw [sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),
    sum_erase_eq_sub (mem_univ _),sum_erase_eq_sub (mem_univ _),
    sum_law _ _ p.total,p.total] at ht
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hi)
  unfold squares at hb
  unfold welfare
  rw [hb] at ht
  linarith only [ht]

theorem compare {R : Rule A n} {p : Dist A} (ho : Ordered p (law R p.val))
    (i : A) {h : ℝ} (hh : squares p = p.val i-(1-p.val i)*h) (hi : p.val i < 1) (d : ℝ) :
    risk R p.val d i ≤ (d+h)*(1-law R p.val i) := by
  have he : squares p = p.val i^2+(1-p.val i)*(p.val i-h) := by rw [hh]; ring
  have ht := other_benefit ho i he hi
  unfold welfare at ht
  unfold risk
  linarith only [ht]

end Rival
end Votes
#print axioms Votes.Rival.compare
