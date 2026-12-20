import VoteTabulate

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} {p : A → ℝ} {k l m : ℕ} {s t x y : ℝ} {U V : Row}

def combo (k : ℕ) (t : ℝ) (U : Row) (x y : ℝ) :=
  t * scan k t U y 0 + (k:ℝ)*(1-t)*(x * scan k t U y 1)

theorem combo_eq (hk : k < m) (hl : l < m) (s t : ℝ) (U V : Row) (x y : ℝ) :
    combo l s V x y * combo k t U y x =
    tables k l s t U V (m+1) x y := by
  let Z := s*t * (scan k t U x 0 * scan l s V y 0) +
    ((l:ℝ)*(1-s)*t) * ((x*scan k t U x 0)*scan l s V y 1) +
    ((k:ℝ)*s*(1-t)) * (scan k t U x 1 * (y*scan l s V y 0)) +
    ((l:ℝ)*k*(1-s)*(1-t)) * ((x*scan k t U x 1)*(y*scan l s V y 1))
  have he : combo l s V x y * combo k t U y x = Z := by
    unfold combo Z
    ring
  rw [he]
  unfold Z
  rw [shift_scan hk t U x 0,shift_scan hl s V y 0,
    shift_scan hk t U x 1,shift_scan hl s V y 1]
  have hk' : k < m+1 := by omega
  have hl' : l < m+1 := by omega
  rw [scan_long hk' t U x 0,scan_long hl' s V y 0,
    scan_long hk' t U x 1,scan_long hl' s V y 1]
  simp only [shifted,sum_mul_sum]
  simp only [mul_sum,←sum_add_distrib,tables]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [tab,paired,Nat.cast_add,add_sub_cancel_right,sub_add_cancel,add_zero,
    show (a:ℤ)+b-(b+1) = a-1 by omega,show (a:ℤ)+b-(b-1) = a+1 by omega]
  ring

theorem combo_order (hp : ∀ a, 0 ≤ p a) (S : List A) (n : ℕ)
    (hkl : k < l) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    combo l s (residuals p S n l s) y x * combo k t (residuals p S n k t) x y ≤
    combo l s (residuals p S n l s) x y * combo k t (residuals p S n k t) y x := by
  have hl : l < l+1 := by omega
  have hk : k < l+1 := by omega
  rw [combo_eq hk hl,combo_eq hk hl]
  exact tables_mono hkl hs ht (is_packed hp S n hkl hs ht) _ hx hxy

end Votes.Caps
#print axioms Votes.Caps.combo_order

