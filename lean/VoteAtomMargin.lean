import VoteAtomSides

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def winMass (p : Dist A) (a b : A) (t : ℕ) (x : Sample A l) :=
  mass p.val x * boosted a t x b

def gap (a b : A) (x : Sample A l) := count x b - count x a

omit [Nontrivial A] in
theorem winMass_nn (p : Dist A) (a b : A) (t : ℕ) (x : Sample A l) :
    0 ≤ winMass p a b t x := mul_nonneg (mass_nn p x) (boost_nn _ _ _ _)

theorem winMass_le (p : Dist A) (hne : a ≠ b) (t : ℕ) (x : Sample A l) :
    winMass p a b t x ≤ winMass p a b 0 x := by
  unfold winMass
  rw [boosted_zero]
  exact mul_le_mul_of_nonneg_left (weaken hne t x) (mass_nn p x)

omit [Nontrivial A] in
theorem winMass_score (p : Dist A) (hne : a ≠ b) (l t : ℕ) :
    Force.score p a b l t =
      ∑ x : Sample A l, (gap a b x:ℝ)*winMass p a b t x := by
  refine sum_congr rfl fun x _ => ?_
  change mass p.val x * (((count x b:ℝ) - count x a)*boosted a t x b) = _
  by_cases hx : b ∈ best (addCount a t (count x))
  · have ht : count x a ≤ count x b := (Nat.le_add_right _ _).trans (survives hne hx).1
    rw [gap,Nat.cast_sub ht,winMass]
    ring
  simp [winMass,boosted,elect_zero _ hx]

theorem high_cost (p : Dist A) (hne : a ≠ b) (l t : ℕ) :
    (t:ℝ)*chance p a l t b +
      (∑ x : Sample A l, ((gap a b x-t:ℕ):ℝ)*winMass p a b 0 x) =
        Force.score p a b l t := by
  rw [winMass_score p hne]
  change (t:ℝ)*(∑ x : Sample A l, winMass p a b t x) + _ = _
  rw [mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases lt_trichotomy (gap a b x) t with h|h|h
  · have hx : b ∉ best (addCount a t (count x)) := by
      intro hmem
      have hh := (survives hne hmem).1
      unfold gap at h
      omega
    have hz : winMass p a b t x = 0 := by simp [winMass,boosted,elect_zero _ hx]
    simp [hz,Nat.sub_eq_zero_of_le h.le]
  · simp [h]
  have he : winMass p a b t x = winMass p a b 0 x := by
    rw [winMass,winMass,boosted_zero,retained (by unfold gap at h;omega)]
  rw [he,Nat.cast_sub h.le]
  ring

theorem low_cost (p : Dist A) (hne : a ≠ b) (l t : ℕ) :
    (t:ℝ)*(chance p a l 0 b - chance p a l t b) -
      (∑ x : Sample A l, ((t-gap a b x:ℕ):ℝ)*winMass p a b 0 x) =
        Force.score p a b l 0 - Force.score p a b l t := by
  have he (x : Sample A l) :
      (t:ℝ)*winMass p a b 0 x - ((t-gap a b x:ℕ):ℝ)*winMass p a b 0 x =
      (gap a b x:ℝ)*winMass p a b 0 x - ((gap a b x-t:ℕ):ℝ)*winMass p a b 0 x := by
    rcases le_total t (gap a b x) with h|h
    · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,Nat.cast_zero];ring
    rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,Nat.cast_zero];ring
  have h := sum_congr (show (univ : Finset (Sample A l)) = univ from rfl) (fun x _ => he x)
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←winMass_score p hne] at h
  rw [←high_cost p hne l t]
  change (t:ℝ)*((∑ x : Sample A l, winMass p a b 0 x) - _) - _ = _
  linarith only [h]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.high_cost
#print axioms Votes.Phase.Sparse.low_cost

