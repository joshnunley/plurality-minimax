import VoteShort

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

variable [Nonempty A]

omit [Nonempty A] in
theorem majority (x : Sample A n) (a : A) (h : n < 2 * count x a) : winners x = {a} := by
  apply exact_winners x _ (count x a) (singleton_nonempty _)
  · simp
  intro b hb
  simp only [mem_singleton] at hb
  have ht : (∑ j ∈ ({b,a} : Finset A), (count x j : ℝ)) ≤ ∑ j, (count x j : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
  rw [sum_insert (by simpa using hb : b ∉ ({a} : Finset A)), sum_singleton, count_total] at ht
  have hu : count x b + count x a ≤ n := by exact_mod_cast ht
  omega

/-- In a sample of three, read an ordered pair first. If it agrees, use
the matched name. Otherwise use the remaining ballot. Averaging over
cyclic orders implements exactly fair Plurality ties. -/
def pairFirst (a b c i : A) := if a = b then (pure a).val i else (pure c).val i

theorem triple_sample (x : Sample A 3) (i : A) :
    3 * (plurality x).val i = pairFirst (x 0) (x 1) (x 2) i +
      pairFirst (x 1) (x 2) (x 0) i + pairFirst (x 2) (x 0) (x 1) i := by
  by_cases ha : x 0 = x 1
  · have he : winners x = {x 1} := majority x _ (by
      simp only [count, card_filter, Fin.sum_univ_three, ha, if_true]; omega)
    rw [singleton_winner x _ he]
    by_cases h : x 1 = x 2
    · simp only [pairFirst, ha, h, if_true]; ring
    simp only [pairFirst, ha, if_true, if_neg h, if_neg (Ne.symm h)]
    ring
  by_cases hb : x 1 = x 2
  · have he : winners x = {x 2} := majority x _ (by
      simp only [count, card_filter, Fin.sum_univ_three, hb, if_true]; omega)
    rw [singleton_winner x _ he]
    have hac : x 0 ≠ x 2 := hb ▸ ha
    simp only [pairFirst, hb, if_true, if_neg hac, if_neg (Ne.symm hac)]
    ring
  by_cases hc : x 2 = x 0
  · have he : winners x = {x 0} := majority x _ (by
      simp only [count, card_filter, Fin.sum_univ_three, hc, if_true]; omega)
    rw [singleton_winner x _ he]
    simp only [pairFirst, hc, if_true, if_neg ha, if_neg (Ne.symm ha)]
    ring
  have he : winners x = {x 0, x 1, x 2} := by
    apply exact_winners x _ 1 (insert_nonempty _ _)
    · intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;>
        simp [count, -sum_boole, card_filter, Fin.sum_univ_three, ha, Ne.symm ha,
          hb, Ne.symm hb, hc, Ne.symm hc]
    · intro j hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      simp [count, -sum_boole, card_filter, Fin.sum_univ_three, Ne.symm hj.1,
        Ne.symm hj.2.1, Ne.symm hj.2.2]
  have hs : (winners x).card = 3 := by
    simp [he, ha, hb, Ne.symm hc]
  simp only [plurality, hs]
  simp only [he, mem_insert, mem_singleton, pairFirst, if_neg ha, if_neg hb,
    if_neg hc, pure]
  by_cases hi : i = x 0
  · subst i; norm_num [ha, Ne.symm ha, hc, Ne.symm hc]
  by_cases hj : i = x 1
  · subst i; norm_num [ha, Ne.symm ha, hb, Ne.symm hb]
  by_cases hk : i = x 2
  · subst i; norm_num [hc, Ne.symm hc, hb, Ne.symm hb]
  simp [hi, hj, hk, Ne.symm hi, Ne.symm hj, Ne.symm hk]

def mix3 (p : Dist A) (f : A → A → A → ℝ) :=
  ∑ a, ∑ b, ∑ c, p.val a * p.val b * p.val c * f a b c

omit [DecidableEq A] [Nonempty A] in
theorem triple_sum (p : Dist A) (f : A → A → A → ℝ) :
    ∑ x : Sample A 3, mass p.val x * f (x 0) (x 1) (x 2) = mix3 p f := by
  let e : Sample A 3 ≃ A × (A × A) :=
    (Fin.consEquiv (fun _ : Fin 3 => A)).symm.trans
      (Equiv.prodCongr (Equiv.refl A) (finTwoArrowEquiv A))
  unfold mix3
  calc
    _ = ∑ z : A × A × A, p.val z.1 * p.val z.2.1 * p.val z.2.2 *
        f z.1 z.2.1 z.2.2 := by
      refine Fintype.sum_equiv e _ _ fun x => ?_
      rw [mass, Fin.prod_univ_three]; rfl
    _ = _ := by simp only [Fintype.sum_prod_type]

omit [DecidableEq A] [Nonempty A] in
theorem cyclic (p : Dist A) (f : A → A → A → ℝ) :
    mix3 p (fun a b c => f b c a) = mix3 p f := by
  unfold mix3
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by ring

def squares (p : Dist A) := ∑ j, p.val j ^ 2

omit [Nonempty A] in
theorem pairFirst_law (p : Dist A) (i : A) :
    mix3 p (fun a b c => pairFirst a b c i) = p.val i * (1 + p.val i - squares p) := by
  have he (a b : A) : ∑ c, p.val a * p.val b * p.val c * pairFirst a b c i =
      p.val a * p.val b * (p.val i + if a = b then (pure a).val i - p.val i else 0) := by
    by_cases h : a = b
    · simp [pairFirst, h, ← sum_mul, ← mul_sum, p.total]
    simp [pairFirst, h, pure, mul_ite]
  have ht (a : A) :
      ∑ b, p.val a * p.val b * (p.val i + if a = b then (pure a).val i - p.val i else 0) =
      p.val a * p.val i + p.val a ^ 2 * (pure a).val i - p.val a ^ 2 * p.val i := by
    simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true,
      ← sum_mul, ← mul_sum, p.total]
    ring
  unfold mix3
  simp_rw [he, ht]
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, p.total, one_mul]
  simp [pure, mul_ite, squares]
  ring

theorem three_law (p : Dist A) (i : A) :
    law (plurality (n := 3)) p.val i = p.val i * (1 + p.val i - squares p) := by
  let f := fun a b c => pairFirst a b c i
  have hv : 3 * law (plurality (n := 3)) p.val i =
      mix3 p f + mix3 p (fun a b c => f b c a) + mix3 p (fun a b c => f c a b) := by
    rw [law, mul_sum, ← triple_sum, ← triple_sum, ← triple_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by
      rw [mul_left_comm, triple_sample, mul_add, mul_add]
  have hr : mix3 p (fun a b c => f c a b) = mix3 p (fun a b c => f b c a) :=
    cyclic p (fun a b c => f b c a)
  rw [hr, cyclic p f] at hv
  have hp : mix3 p f = _ := pairFirst_law p i
  linarith

end Votes

#print axioms Votes.three_law
