import VoteBox

open Finset Function
noncomputable section
namespace Votes.Caps

variable {p s t : ℝ} {k l : ℕ}

def Before (k : ℕ) (s : ℝ) (l : ℕ) (t : ℝ) :=
  k < l ∨ (k = l ∧ s ≤ t)

theorem Before.le (h : Before k s l t) : k ≤ l := by
  rcases h with h|⟨h,_⟩ <;> omega

theorem lid_mono (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : Before k s l t) (i : ℤ) : lid k s i ≤ lid l t i := by
  obtain ⟨hs₁,hs₂⟩ := hs
  obtain ⟨ht₁,ht₂⟩ := ht
  rcases h with h|⟨h,h'⟩ <;> simp only [lid] <;> split_ifs <;>
    first | omega | exact le_rfl | assumption | norm_num

theorem lid_below (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : Before k s l t) : Below (lid k s) (lid l t) := by
  intro i j hij
  rcases hij.eq_or_lt with h'|h'
  · subst i;exact le_rfl
  by_cases hj : j ≤ k
  · rw [show lid k s i = 1 by simp [lid,show i < (k:ℤ) by omega],
        show lid l t i = 1 by simp [lid,show i < (l:ℤ) by have := h.le;omega],mul_one,one_mul]
    exact lid_mono hs ht h j
  rw [show lid k s j = 0 by simp [lid,show ¬j < (k:ℤ) by omega,show j ≠ k by omega],zero_mul]
  exact mul_nonneg (lid_nn hs k _) (lid_nn ht l _)

theorem box_mono (hp : 0 ≤ p) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : Before k s l t) (i : ℤ) : box p k s i ≤ box p l t i :=
  mul_le_mul_of_nonneg_left (lid_mono hs ht h i) (atom_nn hp i)

theorem box_below (hp : 0 ≤ p) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : Before k s l t) : Below (box p k s) (box p l t) := by
  intro i j hij
  simp only [box]
  linarith only [mul_le_mul_of_nonneg_left (lid_below hs ht h i j hij)
    (mul_nonneg (atom_nn hp i) (atom_nn hp j))]

end Votes.Caps
#print axioms Votes.Caps.box_below

