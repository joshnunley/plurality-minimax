import VoteBelow

open Finset Function
noncomputable section
namespace Votes.Phase.Pack
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}

def loss (c e j : A) (x : Sample A n) := harm x c j - harm x e j

theorem loss_add (c e j : A) (x : Sample A n) :
    loss c e j x = (plurality (addVote e x)).val j - (plurality (addVote c x)).val j := by
  unfold loss harm
  ring

theorem on_win (hc : a ≠ c) (he : a ≠ e) {x : Sample A n}
    (hl : loss c e a x ≠ 0) : a ∈ winners x := by
  by_cases h : harm x c a = 0
  · refine active he.symm ?_
    intro h'
    exact hl (by simp [loss,h,h'])
  exact active hc.symm h

omit [Fintype A] [Nontrivial A] in
theorem count_fixed (hc : a ≠ c) (he : a ≠ e) (x : Sample A n) :
    count (label (Equiv.swap c e) x) a = count x a := by
  simpa only [Equiv.swap_apply_of_ne_of_ne hc he] using count_label (Equiv.swap c e) x a

theorem loss_sum (hc : a ≠ c) (he : a ≠ e) (h : p.val e ≤ p.val c)
    (w : Sample A n → ℝ) (heq : ∀ x, w (label (Equiv.swap c e) x) = w x)
    (hn : ∀ x, a ∈ winners x → 0 ≤ w x) :
    0 ≤ ∑ x, mass p.val x * (w x * loss c e a x) := by
  apply pair_comparison p h
  · intro x
    have h₁ := harm_label (Equiv.swap c e) x c a
    have h₂ := harm_label (Equiv.swap c e) x e a
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hc he] at h₁
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hc he] at h₂
    rw [heq,loss,loss,h₁,h₂,←neg_sub,mul_neg]
  intro x hx
  by_cases hz : loss c e a x = 0
  · rw [hz,mul_zero]
  exact mul_nonneg (hn x (on_win hc he hz)) (by rw [loss_add];exact sub_nonneg.mpr (stronger_rival x hc he hx))

theorem mixed_nonpos (hbc : b ≠ c) (hbe : b ≠ e) (hac : a ≠ c) (hae : a ≠ e)
    (h : p.val e ≤ p.val c) (hb : 0 < p.val b) (hab : p.val b ≤ p.val a) :
    mixed (n+1) b p (move b a) (move c e) ≤ 0 := by
  have hs := loss_sum hbc hbe h (gapWeight (n:=n) p b a)
    (fun x => by rw [gapWeight,gapWeight,count_fixed hbc hbe,count_fixed hac hae])
    (fun x hx => sub_nonneg.mpr (mul_le_mul hab (Nat.cast_le.mpr ((win_iff x b).mp hx a))
      (Nat.cast_nonneg _) (p.nn _)))
  have heq (x : Sample A n) : ballot n b (move c e) x = -loss c e b x := by
    rw [ballot,move_payoff,loss_add,neg_sub]
  rw [mixed_ballot]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  apply nonpos_of_mul_nonpos_right _ (mul_pos hb (hb.trans_le hab))
  rw [mul_sum]
  simp only [heq,mul_neg,←mul_assoc,scaled_tilt,sum_neg_distrib]
  simp only [←mul_assoc] at hs
  exact neg_nonpos.mpr hs

end Votes.Phase.Pack
#print axioms Votes.Phase.Pack.mixed_nonpos

