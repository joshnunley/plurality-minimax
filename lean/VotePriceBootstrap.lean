import VotePricePolynomial

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem first_price (ha : Leads p a) (hd : 3/4 ≤ d)
    (he : bench A d < risk (P A n) p.val d a) (hn : 3 ≤ n) : p.val a < 1/3 := by
  have h₁ := raise_to ha hn
  rw [P,three_law] at h₁
  have h₂ := upper_welfare ha (show 0 < n by omega)
  have hd' : 0 ≤ d := by linarith
  have h₃ := mul_le_mul_of_nonneg_left (spread_nonneg p) hd'
  rw [risk] at he
  rw [bench] at he
  by_contra! h
  have h₄ : 1 ≤ d*(1+p.val a) := by
    linarith only [mul_le_mul_of_nonneg_right hd (add_nonneg zero_le_one (p.nn a)),h]
  have h₅ := mul_le_mul_of_nonneg_right h₄ (sub_nonneg.mpr (squares_le ha))
  linarith only [he,h₂,h₃,h₅,mul_le_mul_of_nonneg_left h₁ hd']

theorem price_bootstrap (ha : Leads p a) (hd : 3/4 ≤ d)
    (he : bench A d < risk (P A n) p.val d a)
    (hu : m+1 ≤ n) : (m:ℝ)*((m:ℝ)-1)*p.val a < 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.cast_succ,add_sub_cancel_right]
    by_cases hz : m = 0
    · simp [hz]
    have h₁ := first_price ha hd he (by omega)
    have h₂ : ((m:ℝ)+1)*m*p.val a ≤ 2 := by
      by_cases hm : m ≤ 2
      · have hm' : (m:ℝ) ≤ 2 := by exact_mod_cast hm
        have h₀ : ((m:ℝ)+1)*m ≤ 6 := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
        linarith only [mul_le_mul_of_nonneg_right h₀ (p.nn a),h₁]
      have hm' : 3 ≤ (m:ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
      have h₀ : ((m:ℝ)+1)*m ≤ 2*(m:ℝ)*(m-1) := by nlinarith
      linarith only [mul_le_mul_of_nonneg_right h₀ (p.nn a),ih (by omega)]
    have hs := sharp_price ha (show 0 ≤ d by linarith) he (Nat.succ_pos m) hu
    rw [Nat.cast_succ,add_sub_cancel_right] at hs
    by_contra! h
    have hx : 1/3 ≤ gainPoly (((m:ℝ)+1)*m*p.val a) := by
      unfold gainPoly
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₂)]
    linarith only [hs,hd,mul_le_mul_of_nonneg_left hx (show 0 ≤ d by linarith)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.price_bootstrap

