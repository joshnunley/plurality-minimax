import VoteBoost

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

variable {l t : ℕ}

theorem retained {x : Sample A l} (h : count x a + t < count x b) :
    boosted a t x b = (plurality x).val b := by
  have he : best (addCount a t (count x)) = winners x := by
    change _ = best (count x)
    ext j
    rw [best_iff,best_iff]
    by_cases hj : a = j
    · subst j
      have h₁ : a ≠ b := fun e => by rw [e] at h;omega
      constructor
      · intro hx
        have hu := hx b
        simp only [addCount,h₁,if_false,if_true,zero_add] at hu
        omega
      intro hx
      have hu := hx b
      omega
    have hv : addCount a t (count x) j = count x j := by simp [addCount,hj]
    rw [hv]
    constructor
    · exact fun hx i => (Nat.le_add_left _ _).trans (hx i)
    intro hx i
    by_cases ha : a = i
    · subst i
      simpa [addCount,add_comm] using h.le.trans (hx b)
    simpa [addCount,ha] using hx i
  change (if b ∈ best (addCount a t (count x)) then
    ((best (addCount a t (count x))).card:ℝ)⁻¹ else 0) = _
  rw [he]
  rfl

omit [Nontrivial A] in
theorem chance_nn (p : Dist A) (a : A) (l t : ℕ) (b : A) : 0 ≤ chance p a l t b :=
  sum_nonneg fun x _ => mul_nonneg (mass_nn p x) (boost_nn _ _ _ _)

theorem chance_le (p : Dist A) (hne : a ≠ b) (l t : ℕ) :
    chance p a l t b ≤ chance p a l 0 b := by
  simp only [chance,boosted_zero]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (weaken hne t x) (mass_nn p x)

omit [Nontrivial A] in
theorem kept_score (p : Dist A) (hne : a ≠ b) (l t : ℕ) :
    (t:ℝ) * chance p a l t b ≤ score p a b l t := by
  unfold chance score mean
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (mass_nn p x)
  by_cases h : b ∈ best (addCount a t (count x))
  · apply mul_le_mul_of_nonneg_right _ (boost_nn _ _ _ _)
    rw [le_sub_iff_add_le',←Nat.cast_add]
    exact Nat.cast_le.mpr (survives hne h).1
  simp only [boosted,elect_zero _ h,mul_zero,le_refl]

theorem lost_score (p : Dist A) (hne : a ≠ b) (l t : ℕ) :
    score p a b l 0 - score p a b l t ≤
      (t:ℝ)*(chance p a l 0 b - chance p a l t b) := by
  simp only [score,chance,mean,boosted_zero,←sum_sub_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [←mul_sub,←mul_sub,←mul_sub,mul_left_comm (t:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mass_nn p x)
  rcases lt_or_ge (count x a + t) (count x b) with h|h
  · simp only [retained h,sub_self,mul_zero,le_refl]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (weaken hne t x))
  rw [sub_le_iff_le_add',←Nat.cast_add]
  exact Nat.cast_le.mpr h

theorem tilted_score (p : Dist A) (hne : a ≠ b) (l t : ℕ) :
    score p a b l 0 * chance p a l t b ≤ score p a b l t * chance p a l 0 b := by
  have h := mul_le_mul_of_nonneg_right (lost_score p hne l t) (chance_nn p a l t b)
  have hh := mul_le_mul_of_nonneg_right (kept_score p hne l t)
    (sub_nonneg.mpr (chance_le p hne l t))
  linarith only [h,hh]

end Votes.Phase.Force
#print axioms Votes.Phase.Force.tilted_score

