import VoteTailWideFinish

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

def alphaSmall (m : ℕ) : ℝ := if m ≤ 9 then 3/2 else 17/10
def massNum (m n h : ℕ) : ℝ := (n.choose h:ℝ) * ((m:ℝ)-1)^(n-h)

/-- The alternative in tail_interface.finite, after clearing both
probability denominators. No floating-point probability is an input. -/
def ShortChecks (m n : ℕ) : Prop :=
  ∀ h : ℕ, n < m*h → 2*h < n →
    2*(1+alphaSmall m)*m*massNum m (n-1) h ≤
      ((m:ℝ)-1)*above n h (massNum m n) ∨
    ∀ s : ℕ, h < s → s ≤ n →
      (n:ℝ)*massNum (m-1) (n-s-1) (s-1) ≤ ((↑(m-1):ℝ))^(n-s-1)

theorem atom_as_integer (e : A) (n h : ℕ) :
    size A^n * countAtom e n h = massNum (Fintype.card A) n h := by
  rw [atom_words,sliceMass,size_others];rfl

theorem short_tail (e : A) [Nontrivial (others e)] {h : ℕ} (hn : 101 ≤ n)
    (hl : n < Fintype.card A*h) (hh : 2*h < n)
    (hp : size A * countTail e n h ≤ 1) (hc : ShortChecks (Fintype.card A) n) :
    TailTests e n h (alphaSmall (Fintype.card A)) ∨ FarAtoms e n h := by
  rcases hc h hl hh with h₁|h₁
  · have he : above n h (massNum (Fintype.card A) n) = size A^n*countTail e n h := by
      rw [←mass_above]
      have hs : massNum (Fintype.card A) n = sliceMass e n := by
        ext i;rw [sliceMass,size_others];rfl
      rw [hs]
    refine Or.inl (Or.inl ⟨hp,?_⟩)
    rw [he,←atom_as_integer e] at h₁
    change 2*(1+_)*size A*_ ≤ (size A-1)*_ at h₁
    apply le_of_mul_le_mul_left _ (pow_pos (size_pos A) n)
    have hf : size A * size A^(n-1) = size A^n := by
      rw [←pow_succ',Nat.sub_add_cancel (by omega)]
    linarith only [h₁,congrArg (fun w : ℝ =>
      2*(1+alphaSmall (Fintype.card A))*w*countAtom e (n-1) h) hf]
  obtain ⟨i⟩ := (inferInstance : Nonempty (others e))
  refine Or.inr ⟨i,fun s hs hv => ?_⟩
  have he := h₁ s hs hv
  rw [←card_others e,←atom_as_integer i] at he
  have hb : (n:ℝ)*countAtom i (n-s-1) (s-1) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (pow_pos (size_pos (others e)) (n-s-1))
    rw [mul_one,mul_left_comm]
    exact he
  have ha : 0 ≤ countAtom i (n-s-1) (s-1) :=
    sum_nonneg fun _ _ => mul_nonneg (mass_nn _ _) (by dsimp only;split <;> norm_num)
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg n)
    (cutoff_le_one (by omega))) ha).trans hb

def endpointScale (m : ℕ) : ℝ := 9/10*(1-1/(m:ℝ))

def EndpointChecks (m : ℕ) : Prop :=
  ∃ y : ℝ, 0 ≤ y ∧
    (∀ h : ℕ, h ≤ 100 → alphaSmall m * massNum m 100 h ≤ (m:ℝ)^100 * y) ∧
    (1/2:ℝ)^m ≤ endpointScale m*(1/2-y) ∧
    (1-1/(m:ℝ))^m ≤ endpointScale m*(1-1/(m:ℝ)-y)

theorem atom_bound_from_100 (e : A) (hn : 100 ≤ n) {a y : ℝ} (hy : 0 ≤ y)
    (h0 : ∀ h : ℕ, h ≤ 100 → a * massNum (Fintype.card A) 100 h ≤ size A^100*y) :
    ∀ h, a*countAtom e n h ≤ y := by
  have hm : 1 < size A := by
    unfold size;exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial A)
  induction hn with
  | refl =>
    intro h
    apply le_of_mul_le_mul_left _ (pow_pos (size_pos A) 100)
    rw [mul_left_comm,atom_as_integer]
    by_cases hh : h ≤ 100
    · exact h0 h hh
    rw [massNum,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul,mul_zero]
    positivity
  | @step n hn ih =>
    intro h
    apply le_of_mul_le_mul_left _ (size_pos A)
    rw [mul_left_comm]
    have hs := mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr hm.le)
    cases h with
    | zero =>
      have h₀ : size A * countAtom e (n+1) 0 = (size A-1)*countAtom e n 0 := by
        apply mul_left_cancel₀ (pow_ne_zero n (size_pos A).ne')
        rw [←mul_assoc,←pow_succ,atom_words,mul_left_comm (size A^n),atom_words]
        simp only [sliceMass,size_others,Nat.choose_zero_right,Nat.cast_one,one_mul,
          Nat.sub_zero,pow_succ,mul_comm]
      rw [h₀]
      linarith only [hs,hy]
    | succ h =>
      rw [atom_next]
      linarith only [hs,ih h]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.atom_as_integer
#print axioms Votes.Phase.Sparse.short_tail
#print axioms Votes.Phase.Sparse.atom_bound_from_100
