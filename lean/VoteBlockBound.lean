import VoteOrdered

open Finset Function
noncomputable section
namespace Votes.Caps

namespace Boxes
variable {A : Type} (q : Boxes A) {l h g w : ℕ} {x r : ℝ}

def firstPart (x r : ℝ) (l h g : ℕ) :=
  if g=0 then 0 else scale x r l h g * q.mixedDiff l h g

theorem paired_floor (hx : 1 ≤ x) (hr : 1 ≤ r) (hl : 1 ≤ l) (h g w : ℕ) :
    (if w=0 then q.firstPart x r l h g else 0) + (if w=1 then q.stash x r l h g else 0) ≤
    if w < g then q.pair x r l h g w else 0 := by
  by_cases hgw : w < g
  case neg =>
    rw [if_neg hgw,firstPart,stash]
    split_ifs <;> first | omega | simp
  have hx' := zero_lt_one.trans_le hx
  have hA : 0 ≤ (h:ℝ) * diff q.hit q.hit (l+h) l g w := by
    by_cases he : h = 0
    · simp [he]
    exact mul_nonneg (Nat.cast_nonneg _) (q.hit_same (by omega) hgw)
  have hD : 0 ≤ (h:ℝ)*(l+h)*l / x^2 * diff q.join q.join (l+h) l g w := by
    by_cases he : h = 0
    · simp [he]
    exact mul_nonneg (by positivity) (q.join_same (by omega) hgw)
  have hn := mul_nonneg (mul_nonneg (row_nonneg hx hr (l+h)) (row_nonneg hx hr l))
    (sub_nonneg.mpr (pow_le_pow_right₀ hr hgw.le))
  rw [if_pos hgw,pair]
  by_cases hw : w = 0
  · subst w
    rw [if_pos rfl,if_neg (by omega : (0:ℕ) ≠ 1),add_zero,firstPart,if_neg (by omega),
      mixedDiff,scale,pow_zero]
    rw [pow_zero] at hn
    rw [div_mul_eq_mul_div,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hn
    linarith only [hA,hD]
  have hB := mul_nonneg (Group.ann l h) (q.hit_join hl (by omega : l ≤ l+h)
    (Nat.pos_of_ne_zero hw) hgw)
  have hC : 0 ≤ Group.c l h * diff q.join q.hit (l+h) l g w := by
    by_cases he : h = 0
    · simp [Group.c,he]
    exact mul_nonneg (Group.cnn _ _) (q.join_hit (by omega) (Nat.pos_of_ne_zero hw) hgw)
  have hp := div_nonneg (add_nonneg hB hC) hx'.le
  rw [if_neg hw,zero_add]
  by_cases he : w = 1
  · subst w
    rw [if_pos rfl,stash,if_pos hgw,pow_one]
    rw [pow_one] at hn
    linarith only [mul_nonneg hn (add_nonneg hA hp)]
  rw [if_neg he]
  exact mul_nonneg hn (add_nonneg (add_nonneg hA hp) hD)

theorem block_floor (hx : 1 ≤ x) (hr : 1 ≤ r) (hl : 1 ≤ l) (hn : l ≤ q.n) (h : ℕ) :
    ∑ g ∈ range (q.n+1), (q.firstPart x r l h g + q.stash x r l h g) ≤ q.block x r l h := by
  refine sum_le_sum fun g _ => ?_
  have hm := sum_le_sum (s:=range (q.n+1)) fun w _ => q.paired_floor hx hr hl h g w
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',if_pos (mem_range.mpr (by omega)),
    if_pos (mem_range.mpr (by omega))] at hm
  exact hm
end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.block_floor

