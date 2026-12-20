import VotePrevious
import VoteCovers

open Finset Function
noncomputable section
namespace Votes.Caps

abbrev Grid := ℕ → ℕ → ℝ
def diff (X Y : Grid) (k l g w : ℕ) :=
  fall k g * fall l w * (X k g * Y l w) - fall k w * fall l g * (X k w * Y l g)

namespace Boxes
variable {A : Type} (q : Boxes A) {l h g k w : ℕ}

def hit (k g : ℕ) := if g = 0 then TT (q.F k 0) else T (q.F k g)
def join (k g : ℕ) := if g = 0 then TB (q.F k 1) else B (q.F k (g+1))

theorem hit_nn (k g : ℕ) : 0 ≤ q.hit k g := by
  rw [hit];split
  · exact TT_nonneg (q.poly _ _)
  exact T_nonneg (q.poly _ _)

theorem join_nn (k g : ℕ) : 0 ≤ q.join k g := by
  rw [join];split
  · exact TB_nonneg (q.poly _ _)
  exact B_nonneg (q.poly _ _)

theorem hit_eq (k : ℕ) (hg : 0 < g) : q.hit k g = T (q.F k g) := if_neg hg.ne'
theorem join_eq (k : ℕ) (hg : 0 < g) : q.join k g = B (q.F k (g+1)) := if_neg hg.ne'

def mixedDiff (l h g : ℕ) :=
  Group.a l h * diff q.hit q.join (l+h) l g 0 +
  Group.c l h * diff q.join q.hit (l+h) l g 0

/-- Mixed terms in the high and low count rows, including their
unconditional lower bound when the counts agree. -/
theorem mixed_cost (hl : 1 ≤ l) (h : ℕ) (hg : 1 ≤ g) :
    Group.a l h * (TT (q.F (l+h) 0) * B (q.F l (g+1))) +
      Group.c l h * (TB (q.F (l+h) 1) * T (q.F l g)) ≤
    Group.a l h * (T (q.F (l+h) g) * TB (q.F l 1)) +
      Group.c l h * (B (q.F (l+h) (g+1)) * TT (q.F l 0)) +
      Group.loss l h * q.W (l+h) l g := by
  by_cases he : h = 0
  · subst h
    simp only [Group.loss,Group.a,Group.c,Nat.zero_sub,Nat.cast_zero,zero_add,one_mul,zero_mul,
      add_zero,sub_zero,max_eq_right (Nat.cast_nonneg (α:=ℝ) l)]
    linarith only [mul_le_mul_of_nonneg_left (q.same hl g) (Nat.cast_nonneg (α:=ℝ) l)]
  exact q.mixed (by omega) hg (Group.ann _ _) (Group.cnn _ _)
    (Group.lnn _ _) (le_max_right _ _)

theorem mixed_floor (hl : 1 ≤ l) (h : ℕ) (hg : 1 ≤ g) :
    Group.C l h g * q.prev l h g - Group.D l h g * q.high l h g ≤ q.mixedDiff l h g := by
  have hc := mul_le_mul_of_nonneg_left (q.mixed_cost hl h hg) (fall_nn l g)
  obtain ⟨h₁,h₂⟩ := q.prev_mix l h g
  have hd : 0 ≤ fall (l+h) g - fall l g := sub_nonneg.mpr (fall_le (by omega) _)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hd (Group.ann l h))
  have h₄ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hd (Group.cnn l h))
  have he : q.W (l+h) l g ≤ q.high l h g := le_max_right _ _
  have h₅ := mul_le_mul_of_nonneg_left he (Group.Dnn l h g)
  rw [mixedDiff,diff,diff,fall_zero,fall_zero,q.hit_eq _ hg,q.join_eq _ hg,
    q.hit_eq _ hg,q.join_eq _ hg]
  simp only [hit,join,if_true]
  unfold Group.C Group.D
  unfold Group.D at h₅
  linarith only [hc,h₃,h₄,h₅]

end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.mixed_floor

