import VoteDeficits
import VoteSeries

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} {p : A → ℝ} {k l m : ℕ} {s t x y : ℝ} {U V : Row}

def paired (U V : Row) (m : ℕ) : Row := fun z => V z * U (m-z)

def residuals (p : A → ℝ) (S : List A) (n k : ℕ) (t : ℝ) : Row :=
  fun z => ways p S k t ((n:ℤ) - 3*(k:ℤ) + z)

theorem is_packed (hp : ∀ a, 0 ≤ p a) (S : List A) (n : ℕ)
    (hkl : k < l) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    Packed (paired (residuals p S n k t) (residuals p S n l s) m) m := by
  have hk := ways_good hp ht S k
  have hl := ways_good hp hs S l
  have h := ways_le hp ht hs (show Before k t l s from Or.inl hkl) S
  refine ⟨fun _ => mul_nonneg (hl.nn _) (hk.nn _),?_⟩
  intro u v huv hsum
  unfold paired residuals
  rw [mul_comm,mul_comm (ways _ _ l _ _)]
  exact h.balance hk hl (by omega) (by omega) (by omega)

def tables (k l : ℕ) (s t : ℝ) (U V : Row) (m : ℕ) (x y : ℝ) :=
  ∑ a ∈ range m, ∑ b ∈ range m,
    x^a * y^b * tab k l s t (paired U V (a+b)) a b

theorem tables_mono (hkl : k < l) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : ∀ m, Packed (paired U V m) m)
    (m : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    tables k l s t U V m y x ≤ tables k l s t U V m x y := by
  rw [tables,tables,←sub_nonneg]
  simp only [←sum_sub_distrib]
  apply ordered_sum
  intro a _ b _ hab
  rcases hab.eq_or_lt with rfl|hh
  · simp [mul_comm]
  have ht' := table_order hkl hs ht hh (hm (a+b))
  have hp := pow_order hx hxy hh.le
  rw [Nat.add_comm b a]
  linarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr ht')]

def scan (k : ℕ) (t : ℝ) (U : Row) (x : ℝ) (d : ℤ) :=
  ∑ a ∈ range (k+1), x^a * flat k t a * U (a+d)

def shifted (k : ℕ) (t : ℝ) (U : Row) (x : ℝ) (d : ℤ) (m : ℕ) :=
  ∑ a ∈ range m, x^a * lag k t a * U ((a:ℤ)-1+d)

theorem flat_vanish (h : k < m) (t : ℝ) : flat k t m = 0 := by
  rw [flat,if_neg (show m ≠ 0 by omega),fall,Nat.descFactorial_eq_zero_iff_lt.mpr h,Nat.cast_zero]

theorem scan_long (h : k < m) (t : ℝ) (U : Row) (x : ℝ) (d : ℤ) :
    scan k t U x d = ∑ a ∈ range m, x^a * flat k t a * U (a+d) := by
  apply sum_subset (range_mono (show k+1 ≤ m by omega))
  intro i _ hi
  rw [mem_range] at hi
  rw [flat_vanish (by omega : k < i),mul_zero,zero_mul]

theorem shift_scan (h : k < m) (t : ℝ) (U : Row) (x : ℝ) (d : ℤ) :
    x * scan k t U x d = shifted k t U x d (m+1) := by
  rw [shifted,sum_range_succ',lag_zero,mul_zero,zero_mul,add_zero,scan_long h,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ,lag_next,Nat.cast_succ,add_sub_cancel_right]
  ring

end Votes.Caps
#print axioms Votes.Caps.tables_mono

