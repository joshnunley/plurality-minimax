import VoteStack

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} {p : A → ℝ} {t s : ℝ} {k l b : ℕ} {f g : Row} {x y : ℤ}

theorem ratio_chain {a b c d e f : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hac : a ≤ c) (h₁ : a*f ≤ c*d) (h₂ : c*b ≤ e*f) : a*b ≤ e*d := by
  rcases ha.eq_or_lt with hz|hp
  · rw [←hz,zero_mul];exact mul_nonneg he hd
  apply le_of_mul_le_mul_left _ (hp.trans_le hac)
  linarith only [mul_le_mul_of_nonneg_left h₁ he,mul_le_mul_of_nonneg_left h₂ ha]

theorem stack_jump (hp : ∀ a, 0 ≤ p a) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (h : Jump t b s)
    (hkl : k ≤ l) (hxy : y ≤ x) (S : List A)
    (hf : Regular f) (hg : Regular g) (hfg : Lower f g) :
    stack p k t S f x * stack p (l+b) s S g y ≤
    stack p (k+b) s S f x * stack p l t S g y := by
  induction S generalizing f g with
  | nil => exact le_rfl
  | cons a S ih =>
    have hlow : Before k t l t := hkl.lt_or_eq.imp_right fun he => ⟨he,le_rfl⟩
    have hhigh : Before (k+b) s (l+b) s :=
      (Nat.add_le_add_right hkl b).lt_or_eq.imp_right fun he => ⟨he,le_rfl⟩
    have hu := stack_good hp ht k S hf
    have hv := stack_good hp ht l S hg
    have h₁ := jump_ratio (hp a) ht hs h hu hv
      (stack_le hp ht ht hlow S hf hg hfg) hkl hxy
    have hl := box_lower (hp a) hs hs hhigh
    have h₂ := ih ((box_good (hp a) hs (k+b)).combine hf)
      ((box_good (hp a) hs (l+b)).combine hg)
      (hl.combine (box_good (hp a) hs (k+b)) (box_good (hp a) hs (l+b)) hf hg hfg)
    simp only [stack_pass p _ _ S (box_short _ _ _)] at h₂
    have hm := (box_lower (hp a) ht hs (h.before k)).right
      (box_good (hp a) ht k) (box_good (hp a) hs (k+b)) hu
    exact ratio_chain ((stack_good hp ht k (a::S) hf).nn x)
      ((stack_good hp ht l (a::S) hg).nn y) ((stack_good hp hs (k+b) (a::S) hf).nn x)
      (hm.mono x) h₁ h₂

/-- Increasing all the capacities pays more in the row with smaller
initial capacities and more residual ballots. The parameters on the
two ends of the step are arbitrary when each capacity rises by one. -/
theorem ways_jump (hp : ∀ a, 0 ≤ p a) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (h : Jump t b s)
    (hkl : k ≤ l) (hxy : y ≤ x) (S : List A) :
    ways p S k t x * ways p S (l+b) s y ≤
    ways p S (k+b) s x * ways p S l t y :=
  stack_jump hp ht hs h hkl hxy S unit_good unit_good (Lower.refl unitRow)

end Votes.Caps
#print axioms Votes.Caps.ways_jump

