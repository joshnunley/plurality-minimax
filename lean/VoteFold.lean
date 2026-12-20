import VoteMinor
import Mathlib.Order.Interval.Finset.Nat

open Finset Function
noncomputable section
namespace Votes.Caps

theorem triangular (I : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ I, ∑ l ∈ I, f k l) =
      ∑ l ∈ I, ∑ k ∈ I, if l ≤ k then f k l + (if k = l then 0 else f l k) else 0 := by
  have h (k l : ℕ) : f k l = (if l ≤ k then f k l else 0)+(if k < l then f k l else 0) := by
    split_ifs <;> first | omega | simp
  conv_lhs =>
    enter [2,k,2,l]
    rw [h k l]
  simp only [sum_add_distrib]
  rw [sum_comm,←sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> first | omega | simp

theorem triangle_range (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ Icc 1 n, ∑ l ∈ Icc 1 n, f k l) =
    ∑ l ∈ Icc 1 n, ∑ h ∈ range (n+1-l), (f (l+h) l +
      (if l+h=l then 0 else f l (l+h))) := by
  rw [triangular]
  refine sum_congr rfl fun l hl => ?_
  rw [←sum_filter]
  symm
  refine sum_bij (fun h _ => l+h) ?_ ?_ ?_ ?_
  · intro h hh
    rw [mem_range] at hh
    have hl' := mem_Icc.mp hl
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro i _ j _ h;omega
  · intro k hk
    simp only [mem_filter,mem_Icc] at hk
    exact ⟨k-l,mem_range.mpr (by omega),by omega⟩
  intro h _;rfl

theorem triangle_strict (n : ℕ) (f : ℕ → ℕ → ℝ) (hz : ∀ i, f i i = 0) :
    (∑ k ∈ range (n+1), ∑ l ∈ range (n+1), f k l) =
    ∑ g ∈ range (n+1), ∑ w ∈ range (n+1), if w < g then f g w + f w g else 0 := by
  rw [triangular,sum_comm]
  refine sum_congr rfl fun g _ => sum_congr rfl fun w _ => ?_
  by_cases h : g=w
  · subst w;simp [hz]
  split_ifs <;> first | omega | rfl

theorem shift_zero {F : ℕ → ℝ} {m : ℕ} (h₀ : F 0 = 0) (hm : F m = 0) :
    ∑ i ∈ range m, F i = ∑ i ∈ range m, F (i+1) := by
  have h := sum_range_succ' F m
  rw [sum_range_succ,hm,h₀,add_zero,add_zero] at h
  exact h

theorem sum_pos_indices {F : ℕ → ℝ} (n : ℕ) (h₀ : F 0 = 0) :
    ∑ i ∈ range (n+1), F i = ∑ i ∈ Icc 1 n, F i := by
  have he : (range (n+1)).erase 0 = Icc 1 n := by
    ext i;simp only [mem_erase,mem_range,mem_Icc];omega
  rw [←he]
  have h := sum_erase_add (range (n+1)) F (mem_range.mpr (show 0 < n+1 by omega))
  rw [h₀,add_zero] at h
  exact h.symm

end Votes.Caps
#print axioms Votes.Caps.triangle_range
#print axioms Votes.Caps.triangle_strict

