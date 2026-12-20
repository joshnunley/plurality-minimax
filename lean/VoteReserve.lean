import VoteGapSigns

open Finset Function
noncomputable section
namespace Votes.Caps

namespace Boxes
variable {A : Type} (q : Boxes A) {l h g k : ℕ}

def reserve (l h g : ℕ) :=
  (((h:ℝ)+1)*l / ((l:ℝ)+h+1)^2) * diff q.join q.join (l+h+1) l (g+1) 1

theorem join_double (hl : 1 ≤ l) (h g : ℕ) :
    diff q.join q.join (l+h+1) l (g+1) 1 =
    ((l:ℝ)+h+1)*l *
     (fall (l+h) g * (B (q.F (l+h+1) (g+2)) * B (q.F l 2)) -
      fall (l-1) g * (B (q.F (l+h+1) 2) * B (q.F l (g+2)))) := by
  have he : fall l (g+1) = (l:ℝ) * fall (l-1) g := by
    rw [fall_real,fall_prev hl]
  simp only [diff,join,Nat.succ_ne_zero,↓reduceIte,
    fall_one,fall_top (l+h) g,he]
  push_cast
  ring

theorem join_reorder (h l : ℕ) (hg : 1 ≤ g) :
    B (q.F (l+h+1) 2) * B (q.F l (g+2)) ≤
    B (q.F (l+h+1) (g+2)) * B (q.F l 2) := by
  exact q.shift_compare (by omega : l < l+h+1) (by omega : 1 < g+1) le_rfl
    (z:=fun t => 1-t) (u:=fun t => 1-t)
    (continuous_const.sub continuous_id) (continuous_const.sub continuous_id)
    (fun _ ht => sub_nonneg.mpr ht.2) (fun _ ht => sub_nonneg.mpr ht.2) 1

theorem reserve_floor (hl : 1 ≤ l) (h : ℕ) (hg : 1 ≤ g) :
    Group.U l h g / ((l:ℝ)+h+1) * q.high l h g ≤ q.reserve l h g := by
  have hm := q.high_reserve l h hg
  have h₁ := mul_le_mul_of_nonneg_left hm
    (sub_nonneg.mpr (fall_le (by omega : l-1 ≤ l+h) g))
  have h₂ := mul_le_mul_of_nonneg_left (q.join_reorder h l hg) (fall_nn (l-1) g)
  have h₃ : 0 < (l:ℝ)+h+1 := by positivity
  rw [reserve,q.join_double hl,Group.U]
  field_simp
  linarith only [h₁,h₂,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ ((h:ℝ)+1)*l^2 by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ ((h:ℝ)+1)*l^2 by positivity)]

end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.reserve_floor

