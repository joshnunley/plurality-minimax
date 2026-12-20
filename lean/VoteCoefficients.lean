import VotePriority

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} {p : A → ℝ} {k l : ℕ}

def residual (n k : ℕ) : ℤ := (n:ℤ) - 2*(k:ℤ)

def ff (k : ℕ) := ((k.factorial:ℝ)^2)⁻¹

def C (p : A → ℝ) (S : List A) (n k : ℕ) :=
  ff k * avg (tieRow p S k (residual n k))

def D (p : A → ℝ) (S : List A) (n k : ℕ) :=
  (k:ℝ)*ff k * avg (joinRow p S k (residual n k + 1))

theorem ff_pos (k : ℕ) : 0 < ff k := by
  unfold ff
  have : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  positivity

theorem C_nn (hp : ∀ a, 0 ≤ p a) (S : List A) (n k : ℕ) : 0 ≤ C p S n k :=
  mul_nonneg (ff_pos k).le (tie_nn hp S _ _)

theorem D_nn (hp : ∀ a, 0 ≤ p a) (S : List A) (n k : ℕ) : 0 ≤ D p S n k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (ff_pos k).le) (join_nn hp S _ _)

theorem D_zero (p : A → ℝ) (S : List A) (n : ℕ) : D p S n 0 = 0 := by simp [D]

theorem D_step (p : A → ℝ) (S : List A) (n k : ℕ) :
    ((k:ℝ)+1) * D p S n (k+1) = ff k * avg (joinRow p S (k+1) (residual n k-1)) := by
  have hx : residual n (k+1)+1 = residual n k-1 := by unfold residual;omega
  rw [D,hx,ff,ff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have ht : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  field_simp

theorem forward_coeff (hp : ∀ a, 0 ≤ p a) (S : List A) (n : ℕ) (hkl : k ≤ l) :
    D p S n k * C p S n l ≤ D p S n l * C p S n k := by
  rcases hkl.eq_or_lt with rfl|hl
  · exact le_rfl
  have he := forward_mix hp S hl (show residual n l ≤ residual n k by unfold residual;omega)
  have hff := mul_nonneg (ff_pos k).le (ff_pos l).le
  have hn := mul_nonneg (join_nn hp S k (residual n k+1)) (tie_nn hp S l (residual n l))
  have hf := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl.le : (k:ℝ) ≤ l) hn
  have hh := hf.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg l))
  unfold C D
  linarith only [mul_le_mul_of_nonneg_left hh hff]

theorem backward_coeff (hp : ∀ a, 0 ≤ p a) (S : List A) (n : ℕ) (hkl : k ≤ l) :
    C p S n k * D p S n (l+1) ≤ C p S n l * D p S n (k+1) := by
  rcases hkl.eq_or_lt with rfl|hl
  · exact le_rfl
  have he := backward_mix hp S hl (show residual n l < residual n k by unfold residual;omega)
  have hs := mul_nonneg (ff_pos k).le (ff_pos l).le
  have hr := mul_le_mul_of_nonneg_left he hs
  have ha : C p S n k * (((l:ℝ)+1)*D p S n (l+1)) ≤
      C p S n l * (((k:ℝ)+1)*D p S n (k+1)) := by
    rw [D_step,D_step,C,C]
    linarith only [hr]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<k+1 by positivity)
  have hk : (k:ℝ)+1 ≤ (l:ℝ)+1 := by exact_mod_cast (show k+1 ≤ l+1 by omega)
  linarith only [ha,mul_le_mul_of_nonneg_right hk (mul_nonneg (C_nn hp S n k) (D_nn hp S n (l+1)))]

end Votes.Caps
#print axioms Votes.Caps.forward_coeff
#print axioms Votes.Caps.backward_coeff

