import VoteCredit
import VoteGroup

open Finset Function
noncomputable section
namespace Votes.Caps

namespace Boxes
variable {A : Type} (q : Boxes A) {l h g k d : ℕ}

def prev (l : ℕ) : ℕ → ℕ → ℝ
  | 0,_ => 0
  | h+1,g => if 3 < g then max (prev l h (g-3)) (q.W (l+h) l (g-3)) else 0

def high (l h g : ℕ) := max (q.prev l h g) (q.W (l+h) l g)

theorem prev_next (l h : ℕ) (hg : 1 ≤ g) :
    q.prev l (h+1) (g+3) = q.high l h g := by
  rw [prev,if_pos (show 3 < g+3 by omega),Nat.add_sub_cancel,high]

theorem prev_nn (l h g : ℕ) : 0 ≤ q.prev l h g := by
  cases h with
  | zero => exact le_rfl
  | succ h =>
    rw [prev];split
    · exact (q.W_nn _ _ _).trans (le_max_right _ _)
    exact le_rfl

theorem high_nn (l h g : ℕ) : 0 ≤ q.high l h g :=
  (q.prev_nn _ _ _).trans (le_max_left _ _)

theorem prev_attains (l h g : ℕ) :
    q.prev l h g = 0 ∨ ∃ j b : ℕ, l ≤ j ∧ j < l+h ∧ 1 ≤ b ∧
      3*(l+h)+b = g+3*j ∧ q.prev l h g = q.W j l b := by
  induction h generalizing g with
  | zero => exact Or.inl rfl
  | succ h ih =>
    rw [prev]
    split
    next hg =>
      rcases le_total (q.W (l+h) l (g-3)) (q.prev l h (g-3)) with hle|hle
      · rw [max_eq_left hle]
        rcases ih (g-3) with hz|⟨j,b,hl,hj,hb,he,hv⟩
        · exact Or.inl hz
        exact Or.inr ⟨j,b,hl,by omega,hb,by omega,hv⟩
      exact Or.inr ⟨l+h,g-3,by omega,by omega,by omega,by omega,max_eq_right hle⟩
    exact Or.inl rfl

theorem prev_mix (l h g : ℕ) :
    q.prev l h g ≤ T (q.F (l+h) g) * TB (q.F l 1) ∧
    2*q.prev l h g ≤ B (q.F (l+h) (g+1)) * TT (q.F l 0) := by
  rcases q.prev_attains l h g with hz|⟨j,b,hl,hj,_,he,hv⟩
  · rw [hz,mul_zero]
    exact ⟨mul_nonneg (T_nonneg (q.poly _ _)) (TB_nonneg (q.poly _ _)),
      mul_nonneg (B_nonneg (q.poly _ _)) (TT_nonneg (q.poly _ _))⟩
  rw [hv]
  exact q.mixed_credit (by omega) hj hl he

theorem high_reserve (l h : ℕ) (hg : 1 ≤ g) :
    3*q.high l h g ≤ B (q.F (l+h+1) (g+2)) * B (q.F l 2) := by
  unfold high
  rcases le_total (q.prev l h g) (q.W (l+h) l g) with hle|hle
  · rw [max_eq_right hle]
    exact q.reserve_credit (by omega) le_rfl hg (by omega)
  rw [max_eq_left hle]
  rcases q.prev_attains l h g with hz|⟨j,b,hl,hj,hb,he,hv⟩
  · rw [hz,mul_zero]
    exact mul_nonneg (B_nonneg (q.poly _ _)) (B_nonneg (q.poly _ _))
  rw [hv]
  exact q.reserve_credit hl hj.le hb he

theorem absent (he : q.n + d < 3*k) : q.F k d = fun _ => 0 := by
  funext t
  unfold F residuals
  exact ways_neg _ _ _ _ (by omega)

theorem prev_end (he : q.n+g < 3*(l+h)) : q.prev l h g = 0 := by
  have h₁ := (q.prev_mix l h g).1
  rw [q.absent he,mean_t,zero_div,zero_mul] at h₁
  exact h₁.antisymm (q.prev_nn _ _ _)

end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.prev_mix
#print axioms Votes.Caps.Boxes.high_reserve
#print axioms Votes.Caps.Boxes.prev_end

