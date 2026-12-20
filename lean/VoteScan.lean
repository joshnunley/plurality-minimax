import VoteCombo
import VoteExtend

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} {p : A → ℝ} {k l m : ℕ} {s t x y : ℝ}

theorem fall_atom (hx : 0 < x) (hm : m ≤ k) :
    atom x k * (x⁻¹^m * fall k m) = atom x (k-m : ℕ) := by
  rw [atom_nat,atom_nat,fall,inv_pow,← Nat.factorial_mul_descFactorial hm,Nat.cast_mul]
  have h₁ : x^k = x^(k-m) * x^m := by rw [←pow_add,Nat.sub_add_cancel hm]
  have h₂ : 0 < ((k-m).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h₃ : 0 < (k.descFactorial m:ℝ) := by
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h =>
      (Nat.descFactorial_eq_zero_iff_lt.mp h).not_ge hm))
  rw [h₁]
  field_simp

theorem flat_atom (hx : 0 < x) (hm : m ≤ k) (t : ℝ) :
    atom x k * (x⁻¹^m * flat k t m) = box x k t ((k:ℤ)-m) := by
  rw [box,←Nat.cast_sub hm]
  by_cases h : m = 0
  · subst m;simp [lid]
  rw [flat,if_neg h,fall_atom hx hm,lid,if_pos (by omega),mul_one]

theorem ways_scan (p : A → ℝ) (S : List A) (n k : ℕ) {j : A}
    (hj : 0 < p j) (t : ℝ) (d : ℤ) :
    ways p (j::S) k t (residual n k+d) =
      atom (p j) k * scan k t (residuals p S n k t) (p j)⁻¹ d := by
  change conv (box (p j) k t) (ways p S k t) _ = _
  rw [conv_eq (box_support _ _ _),scan,mul_sum]
  symm
  refine sum_bij (fun i _ => (k:ℤ)-i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc];omega
  · intro i _ j _ he;omega
  · intro z hz
    rw [mem_Icc] at hz
    exact ⟨((k:ℤ)-z).toNat,mem_range.mpr (by omega),by omega⟩
  intro i hi
  rw [mem_range] at hi
  rw [←mul_assoc,flat_atom hj (show i ≤ k by omega),residuals,residual]
  congr 2
  omega

end Votes.Caps
#print axioms Votes.Caps.ways_scan

