import VoteStack
import VoteMultinomial

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type}

theorem ways_neg (p : A → ℝ) (S : List A) (k : ℕ) (t : ℝ) {x : ℤ} (hx : x < 0) :
    ways p S k t x = 0 := by
  induction S generalizing x with
  | nil => exact if_neg hx.ne
  | cons a S ih =>
    change conv (box (p a) k t) (ways p S k t) x = 0
    rw [conv_eq (box_support _ _ _)]
    refine sum_eq_zero fun i hi => ?_
    have hi' := (mem_Icc.mp hi).1
    rw [ih (show x-i < 0 by omega),mul_zero]

theorem conv_nat (p : ℝ) (g : Row) (hg : ∀ x, x < 0 → g x = 0)
    (k : ℕ) (t : ℝ) (n : ℕ) :
    conv (box p k t) g n = ∑ i ∈ range (n+1), box p k t i * g ((n:ℤ)-i) := by
  let S := (range (n+1)).image (fun i : ℕ => (i:ℤ))
  have hf : support (fun i : ℤ => box p k t i * g ((n:ℤ)-i)) ⊆ ↑S := by
    intro i hi
    change box p k t i * g ((n:ℤ)-i) ≠ 0 at hi
    have h₁ := (mem_Icc.mp (box_support _ _ _ i (left_ne_zero_of_mul hi))).1
    have h₂ : i ≤ n := by
      by_contra! hh
      exact (right_ne_zero_of_mul hi) (hg _ (by omega))
    exact mem_image.mpr ⟨i.toNat,mem_range.mpr (by omega),by omega⟩
  rw [conv,finsum_eq_sum_of_support_subset _ hf]
  unfold S
  rw [sum_image]
  exact fun a _ b _ hab => by simpa using hab

def cover (k : ℕ) (t : ℝ) : A → Coefs := fun _ n => lid k t n

theorem kernel_ways (p : A → ℝ) (S : List A) (k : ℕ) (t : ℝ) (n : ℕ) :
    kernel p (cover k t) S n = ways p S k t n := by
  induction S generalizing n with
  | nil => simp [kernel,ways,unitRow]
  | cons a S ih =>
    change _ = conv (box (p a) k t) (ways p S k t) n
    rw [conv_nat _ _ (fun _ => ways_neg p S k t),kernel,times]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [ih,Nat.cast_sub (show i ≤ n by omega)]
    rfl

def extended (p : A → ℝ) (w : A → Coefs) (S : List A) (x : ℤ) :=
  if 0 ≤ x then kernel p w S x.toNat else 0

theorem extended_nat (p : A → ℝ) (w : A → Coefs) (S : List A) (n : ℕ) :
    extended p w S n = kernel p w S n := by simp [extended]

theorem extended_ways (p : A → ℝ) (S : List A) (k : ℕ) (t : ℝ) (x : ℤ) :
    extended p (cover k t) S x = ways p S k t x := by
  rcases le_or_gt 0 x with h|h
  · rw [extended,if_pos h,kernel_ways,Int.toNat_of_nonneg h]
  rw [extended,if_neg h.not_ge,ways_neg p S k t h]

def pin (h : ℕ) : Coefs := fun i => if i = h then 1 else 0

theorem pin_head (p : A → ℝ) (w : A → Coefs) (a : A) (S : List A) {h : ℕ}
    (ha : w a = pin h) (x : ℤ) :
    extended p w (a::S) x = atom (p a) h * extended p w S (x-h) := by
  rcases le_or_gt 0 x with hx|hx
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hx
    rw [extended_nat,kernel,ha,times]
    simp only [piece,pin,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_eq',mem_range]
    by_cases he : h ≤ n
    · rw [if_pos (show h < n+1 by omega),← Nat.cast_sub he,extended_nat]
    rw [if_neg (show ¬ h < n+1 by omega),extended,if_neg (by omega),mul_zero]
  rw [extended,if_neg hx.not_ge,extended,if_neg (by omega),mul_zero]

end Votes.Caps
#print axioms Votes.Caps.pin_head
#print axioms Votes.Caps.extended_ways

