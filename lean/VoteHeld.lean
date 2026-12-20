import VoteTelescope

open Finset Function
noncomputable section
namespace Votes.Caps

namespace Boxes
variable {A : Type} (q : Boxes A) {l h g k : ℕ} {x r : ℝ}

def stash (x r : ℝ) (l h g : ℕ) :=
  if 1 < g then
    row x r (l+h) * row x r l * (r^g-r) *
      ((h:ℝ)*(l+h)*l / x^2 * diff q.join q.join (l+h) l g 1)
  else 0

theorem stash_shift (hx : 1 ≤ x) (hr : 1 ≤ r) (l h : ℕ) (hg : 0 < g) :
    q.stash x r l (h+1) (g+1) = scale x r l h g * q.reserve l h g := by
  have hu := zero_lt_one.trans_le hx
  have hs := row_step hr (l+h) x
  rw [Nat.cast_add] at hs
  rw [stash,if_pos (by omega),←Nat.add_assoc,scale,reserve,pow_succ]
  push_cast
  rw [show (l:ℝ)+(h+1)=l+h+1 by ring]
  have hk : 0 < (l:ℝ)+h+1 := by positivity
  rw [show row x r (l+h) = row x r (l+h+1)*r*((l:ℝ)+h+1)^3 / x from
    (eq_div_iff hu.ne').mpr hs.symm]
  field_simp

theorem stash_zero (x r : ℝ) (l g : ℕ) : q.stash x r l 0 g = 0 := by simp [stash]

theorem stash_top (x r : ℝ) (l h : ℕ) :
    q.stash x r l h (q.n+1) = 0 := by
  rw [stash]
  split
  next hg =>
    by_cases he : l+h ≤ q.n
    · have h₁ : fall (l+h) (q.n+1) = 0 := by
        rw [fall,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : l+h < q.n+1),Nat.cast_zero]
      have h₂ : fall l (q.n+1) = 0 := by
        rw [fall,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : l < q.n+1),Nat.cast_zero]
      simp [diff,h₁,h₂]
    rw [diff,q.join_eq _ (show 0 < q.n+1 by omega),q.join_eq (l+h) (show 0 < 1 by omega),
      q.absent (by omega : q.n+(q.n+1+1) < 3*(l+h)),
      q.absent (by omega : q.n+(1+1) < 3*(l+h)),mean_b]
    ring
  rfl

theorem stash_end (x r : ℝ) (he : q.n < l+h) (hg : g ≤ q.n) :
    q.stash x r l h g = 0 := by
  rw [stash]
  split
  next hh =>
    rw [diff,q.join_eq _ (show 0 < g by omega),q.join_eq (l+h) (show 0 < 1 by omega),
      q.absent (by omega : q.n+(g+1) < 3*(l+h)),
      q.absent (by omega : q.n+(1+1) < 3*(l+h)),mean_b]
    ring
  rfl

end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.stash_shift
#print axioms Votes.Caps.Boxes.stash_end

