import VoteReserve
import VoteScale

open Finset Function
noncomputable section
namespace Votes.Caps

theorem sum_shift {F : ℕ → ℝ} {n : ℕ} (hn : ∀ j, 0 ≤ F j)
    (hz : ∀ j, n < j → F j = 0) (d : ℕ) :
    ∑ j ∈ Icc 1 n, F (j+d) ≤ ∑ j ∈ Icc 1 n, F j := by
  have he : ∑ j ∈ Icc 1 n, F (j+d) = ∑ k ∈ (Icc 1 n).image (·+d), F k :=
    (sum_image (fun i _ j _ h => Nat.add_right_cancel h)).symm
  rw [he]
  have hi : (Icc 1 n).image (·+d) ⊆ Icc 1 (n+d) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    rw [mem_Icc] at hi ⊢
    omega
  refine (sum_le_sum_of_subset_of_nonneg hi fun i _ _ => hn i).trans_eq ?_
  symm
  refine sum_subset (Icc_subset_Icc_right (by omega)) ?_
  intro j hj hj'
  rw [mem_Icc] at hj hj'
  exact hz j (by omega)

namespace Boxes
variable {A : Type} (q : Boxes A) {l h g : ℕ} {x r : ℝ}

def pot (x r : ℝ) (l h g : ℕ) :=
  scale x r l h g * (Group.carry l h g * q.prev l h g)

def grouped (x r : ℝ) (l h g : ℕ) :=
  scale x r l h g * (q.mixedDiff l h g + q.reserve l h g)

theorem pot_nn (hx : 1 ≤ x) (hr : 1 ≤ r) (l h g : ℕ) :
    0 ≤ q.pot x r l h g :=
  mul_nonneg (scale_nn hx hr _ _ _) (mul_nonneg (Group.carry_nn _ _ _) (q.prev_nn _ _ _))

theorem pot_vanish (x r : ℝ) (hbig : l+h < g ∨ q.n < l+h) : q.pot x r l h g = 0 := by
  by_cases hg : l+h < g
  · have hx : fall (l+h) g = 0 := by simp [fall,Nat.descFactorial_eq_zero_iff_lt.mpr hg]
    have hy : fall l g = 0 := by
      rw [fall,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : l < g),Nat.cast_zero]
    simp [pot,Group.carry,Group.J,Group.C,hx,hy]
  rw [pot,q.prev_end (by omega),mul_zero,mul_zero]

theorem carried (hl : 1 ≤ l) (h : ℕ) (hg : 1 ≤ g) :
    Group.carry l h g * q.prev l h g ≤ q.mixedDiff l h g + q.reserve l h g +
      Group.carry l (h+1) (g+3) / ((l:ℝ)+h+1)^3 * q.high l h g := by
  have h₁ := q.mixed_floor hl h hg
  have h₂ := q.reserve_floor hl h hg
  have h₃ := mul_le_mul_of_nonneg_right (Group.step hl h hg) (q.high_nn l h g)
  have h₄ := mul_le_mul_of_nonneg_left (show q.prev l h g ≤ q.high l h g from le_max_left _ _)
    (div_nonneg (Group.Jnn l h g) (show 0 ≤ (l:ℝ)+h+1 by positivity))
  rw [Group.carry]
  linarith only [h₁,h₂,h₃,h₄]

theorem pay_next (hx : 1 ≤ x) (hr : 1 ≤ r) (hl : 1 ≤ l) (h : ℕ) (hg : 1 ≤ g) :
    q.pot x r l h g ≤ q.grouped x r l h g + q.pot x r l (h+1) (g+3) := by
  have ht := scale_step hx hr l h g
  have hn : 0 < ((l:ℝ)+h+1)^3 := by positivity
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mpr ht)
    (mul_nonneg (Group.carry_nn l (h+1) (g+3)) (q.high_nn l h g))
  have hf := mul_le_mul_of_nonneg_left (q.carried hl h hg) (scale_nn hx hr l h g)
  rw [pot,grouped,pot,q.prev_next l h hg]
  simp only [div_eq_mul_inv] at he hf
  linarith only [he,hf]
end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.pay_next

