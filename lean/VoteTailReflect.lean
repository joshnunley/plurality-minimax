import VoteTailDerivative

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem bin_reflect_step {u : ℝ} (hu : 1 ≤ u) (hx : 0 ≤ x) (hh : x ≤ 1)
    (j : ℕ) (hj : (j:ℝ) ≤ u) :
    (u+x)^j * (u-j*x) ≤ (u-x)^j * (u+j*x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ] at hj ⊢
    have hp : 0 < u-j*x := by nlinarith
    have hn : 0 ≤ u-((j:ℝ)+1)*x := by nlinarith
    have h₀ := mul_le_mul_of_nonneg_right (ih (by linarith))
      (mul_nonneg (by linarith : 0 ≤ u+x) hn)
    have he : (u+j*x)*(u+x)*(u-((j:ℝ)+1)*x) ≤
        (u-j*x)*(u-x)*(u+((j:ℝ)+1)*x) := by
      linarith only [show (0:ℝ) ≤ (j:ℝ)*(j+1)*x^3 by positivity]
    have ht := mul_le_mul_of_nonneg_left he
      (pow_nonneg (by linarith : 0 ≤ u-x) j)
    rw [pow_succ,pow_succ]
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₀,ht]

theorem bin_reflect {k : ℕ} (hk : 1 ≤ k) (hx : 0 ≤ x) (hu : x ≤ 1) :
    ((k:ℝ)+x)^k * (1-x) ≤ ((k:ℝ)-x)^k * (1+x) := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hh := bin_reflect_step hp hx hu k le_rfl
  apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < k)
  linarith only [hh]

theorem bin_reflect_power {k : ℕ} (hk : 1 ≤ k) {h j : ℕ} (hj : j ≤ k*h)
    (hx : 0 ≤ x) (hu : x ≤ 1) :
    (1-x)^h*((k:ℝ)+x)^j ≤ (1+x)^h*((k:ℝ)-x)^j := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  rcases hu.eq_or_lt with rfl|hu
  · by_cases hh : h=0
    · have h₀ : j=0 := by simp [hh] at hj;exact hj
      simp [hh,h₀]
    rw [sub_self,zero_pow hh,zero_mul]
    exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have hd : 0 < (k:ℝ)-x := by linarith
  have hh := pow_le_pow_left₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hu.le))
    (bin_reflect hk hx hu.le) h
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul] at hh
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hj
  rw [hv,pow_add,pow_add] at hh
  apply le_of_mul_le_mul_right _ (pow_pos hd v)
  have h₁ := pow_le_pow_left₀ hd.le (show (k:ℝ)-x ≤ k+x by linarith) v
  linarith only [hh,mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr hu.le) h) (by positivity : 0 ≤ ((k:ℝ)+x)^j))]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.bin_reflect
#print axioms Votes.Phase.Sparse.bin_reflect_power

