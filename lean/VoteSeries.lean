import VoteCoefficients

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} {p : A → ℝ} {x y : ℝ}

theorem pow_order (hx : 0 ≤ x) (hy : x ≤ y) {i j : ℕ} (hij : i ≤ j) :
    x^j * y^i ≤ x^i * y^j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add,pow_add]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hy d)
    (mul_nonneg (pow_nonneg hx i) (pow_nonneg (hx.trans hy) i))]

def H (p : A → ℝ) (S : List A) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range (n+1), C p S n k * x^k

def J (p : A → ℝ) (S : List A) (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range n, D p S n (k+1) * x^k

theorem J_nn (hp : ∀ a, 0 ≤ p a) (S : List A) (n : ℕ) (hx : 0 ≤ x) :
    0 ≤ J p S n x :=
  sum_nonneg fun k _ => mul_nonneg (D_nn hp S n (k+1)) (pow_nonneg hx _)

theorem J_mul (p : A → ℝ) (S : List A) (n : ℕ) (x : ℝ) :
    x * J p S n x = ∑ k ∈ range (n+1), D p S n k * x^k := by
  rw [sum_range_succ',D_zero,zero_mul,add_zero,J,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [pow_succ];ring

def shiftD (p : A → ℝ) (S : List A) (n k : ℕ) :=
  if k < n then D p S n (k+1) else 0

theorem J_eq (p : A → ℝ) (S : List A) (n : ℕ) (x : ℝ) :
    J p S n x = ∑ k ∈ range (n+1), shiftD p S n k * x^k := by
  rw [sum_range_succ,show shiftD p S n n = 0 by simp [shiftD],zero_mul,add_zero]
  exact sum_congr rfl fun k hk => by rw [shiftD,if_pos (mem_range.mp hk)]

theorem up_series (hp : ∀ a, 0 ≤ p a) (S : List A) (n : ℕ)
    (hx : 0 ≤ x) (hy : x ≤ y) :
    H p S n y * (x * J p S n x) ≤ H p S n x * (y * J p S n y) := by
  rw [J_mul,J_mul,H,H]
  refine minor ?_ (fun _ _ _ _ hij => pow_order hx hy hij)
  intro i _ j _ hij
  rw [mul_comm,mul_comm (C _ _ _ i)]
  exact forward_coeff hp S n hij

theorem down_series (hp : ∀ a, 0 ≤ p a) (S : List A) (n : ℕ)
    (hx : 0 ≤ x) (hy : x ≤ y) :
    J p S n y * H p S n x ≤ J p S n x * H p S n y := by
  rw [J_eq,J_eq,H,H]
  refine minor ?_ (fun _ _ _ _ hij => pow_order hx hy hij)
  intro i _ j _ hij
  by_cases h : j < n
  · rw [shiftD,if_pos h,shiftD,if_pos (hij.trans_lt h),mul_comm,mul_comm _ (C _ _ _ j)]
    exact backward_coeff hp S n hij
  rw [shiftD,if_neg h,zero_mul]
  exact mul_nonneg (by unfold shiftD;split;exact D_nn hp _ _ _;exact le_rfl) (C_nn hp _ _ _)

def event (p : A → ℝ) (S : List A) (n : ℕ) (x y : ℝ) :=
  H p S n (x*y) + x * J p S n (x*y)

theorem event_order (hp : ∀ a, 0 ≤ p a) (S : List A) (n : ℕ)
    {z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hz : x ≤ z) :
    event p S n x y * event p S n y z ≤ event p S n y x * event p S n z y := by
  have hxy := mul_nonneg hx hy.le
  have hzy := mul_nonneg (hx.trans hz) hy.le
  have hle := mul_le_mul_of_nonneg_right hz hy.le
  have hu := up_series hp S n hxy hle
  have hd := down_series hp S n hxy hle
  have h₁ : H p S n (z*y) * (x * J p S n (x*y)) ≤
      H p S n (x*y) * (z * J p S n (z*y)) := by
    apply le_of_mul_le_mul_left _ hy
    linarith only [hu]
  unfold event
  rw [mul_comm y z,mul_comm y x]
  linarith only [h₁,mul_le_mul_of_nonneg_left hd hy.le,
    mul_le_mul_of_nonneg_right hz (mul_nonneg hy.le
      (mul_nonneg (J_nn hp S n hxy) (J_nn hp S n hzy)))]

end Votes.Caps
#print axioms Votes.Caps.event_order

