import VotePerm

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

/-! Bayes scores under the uniform permutation prior. We do not divide by a
likelihood, so the result holds when some candidates have zero observed share. -/

def aligned (p : Dist A) (w : A → ℝ) :=
  ∀ i j, w i < w j → p.val i ≤ p.val j

def twist (a b : A) : Equiv.Perm (Equiv.Perm A) where
  toFun π := (Equiv.swap a b).trans π
  invFun π := (Equiv.swap a b).trans π
  left_inv π := by ext j; simp
  right_inv π := by ext j; simp

omit [Fintype A] in
theorem twist_apply (a b : A) (π : Equiv.Perm A) (j : A) :
    twist a b π j = π (Equiv.swap a b j) := rfl

theorem twisted_exchange (p : Dist A) (x : Sample A n) {a b : A}
    (hc : count x b ≤ count x a) (π : Equiv.Perm A)
    (hp : p.val (π b) ≤ p.val (π a)) :
    mass (pull p (twist a b π)).val x ≤ mass (pull p π).val x :=
  exchange (pull p π) x hc hp

theorem score_pair (p : Dist A) (w : A → ℝ) (hw : aligned p w)
    (x : Sample A n) {a b : A} (hc : count x b ≤ count x a) (π : Equiv.Perm A) :
    0 ≤ (mass (pull p π).val x - mass (pull p (twist a b π)).val x) *
      (w (π a) - w (π b)) := by
  rcases lt_trichotomy (w (π b)) (w (π a)) with h|h|h
  · exact mul_nonneg (sub_nonneg.mpr (twisted_exchange p x hc π (hw _ _ h)))
      (sub_nonneg.mpr h.le)
  · rw [h, sub_self, mul_zero]
  · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ?_) (sub_nonpos.mpr h.le)
    have he := twisted_exchange p x hc (twist a b π) (by
      simp only [twist_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hw _ _ h)
    have hi : twist a b (twist a b π) = π := (twist a b).left_inv π
    rwa [hi] at he

def score (p : Dist A) (w : A → ℝ) (x : Sample A n) (j : A) :=
  ∑ π : Equiv.Perm A, mass (pull p π).val x * w (π j)

theorem score_order (p : Dist A) (w : A → ℝ) (hw : aligned p w)
    (x : Sample A n) {a b : A} (hc : count x b ≤ count x a) :
    score p w x b ≤ score p w x a := by
  let f (π : Equiv.Perm A) := mass (pull p π).val x * w (π a) -
    mass (pull p π).val x * w (π b)
  have h : 0 ≤ ∑ π : Equiv.Perm A, (f π + f (twist a b π)) := by
    refine sum_nonneg fun π _ => ?_
    have he : f π + f (twist a b π) =
        (mass (pull p π).val x - mass (pull p (twist a b π)).val x) *
        (w (π a) - w (π b)) := by
      simp only [f, twist_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    rw [he]
    exact score_pair p w hw x hc π
  rw [sum_add_distrib, Equiv.sum_comp (twist a b) f] at h
  have ht : 0 ≤ ∑ π, f π := by linarith
  simpa only [f, sum_sub_distrib, sub_nonneg, score] using ht

omit [DecidableEq A] in
theorem mix_le {s : Dist A} {f : A → ℝ} {B : ℝ} (h : ∀ j, f j ≤ B) :
    ∑ j, s.val j * f j ≤ B := by
  calc
    _ ≤ ∑ j, s.val j * B := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (s.nn j)
    _ = B := by rw [← sum_mul, s.total, one_mul]

theorem score_optimal (p : Dist A) (w : A → ℝ) (hw : aligned p w)
    {R : Rule A n} (hR : top R) (S : Rule A n) (x : Sample A n) :
    ∑ j, (S x).val j * score p w x j ≤ ∑ j, (R x).val j * score p w x j := by
  let B := ∑ j, (S x).val j * score p w x j
  calc
    _ = ∑ i, (R x).val i * B := by rw [← sum_mul, Dist.total, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun a _ => ?_
      by_cases ha : (R x).val a = 0
      · rw [ha, zero_mul, zero_mul]
      apply mul_le_mul_of_nonneg_left _ ((R x).nn a)
      apply mix_le
      intro b
      exact score_order p w hw x ((count_le x b).trans_eq (hR x a ha).symm)

end Votes

#print axioms Votes.score_optimal
