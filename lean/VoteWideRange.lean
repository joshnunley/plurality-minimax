import VoteWideTrial

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem price_small (ha : Leads p a) (hd : 24/25 ≤ d)
    (he : bench A d < risk (P A n) p.val d a)
    (hm : 1 ≤ m) (hu : m+1 ≤ n) (hs : (m:ℝ)^2 * p.val a ≤ 1) :
    (m:ℝ)*((m:ℝ)-1)*p.val a < 1/6 := by
  have hp := price ha (show 0 ≤ d by linarith) he hm hu hs
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hz : 0 ≤ 1+(m:ℝ)*((m:ℝ)-1)/4*p.val a := by
    have := sub_nonneg.mpr h
    have := p.nn a
    positivity
  linarith only [hp,mul_le_mul_of_nonneg_right hd hz]

theorem bootstrap (ha : Leads p a) (hd : 24/25 ≤ d)
    (he : bench A d < risk (P A n) p.val d a)
    (hp : p.val a ≤ 1/4) (hu : m ≤ n) :
    (m:ℝ)^2*p.val a ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    by_cases hm : m ≤ 1
    · have h : (m:ℝ) ≤ 1 := by exact_mod_cast hm
      have hh : ((m:ℝ)+1)^2 ≤ 4 := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
      linarith only [mul_le_mul_of_nonneg_right hh (p.nn a),hp]
    have h := price_small ha hd he (show 1 ≤ m by omega) hu (ih (by omega))
    have h₂ : 2 ≤ (m:ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    have hv : ((m:ℝ)+1)^2 ≤ 6*((m:ℝ)*(m-1)) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hv (p.nn a),h]

theorem small_max (ha : Leads p a) (hn : 9 ≤ n) (hd : 24/25 ≤ d)
    (he : bench A d < risk (P A n) p.val d a)
    (hp : p.val a ≤ 1/4) : (n:ℝ)^2*p.val a ≤ 1/4 := by
  cases n with
  | zero => omega
  | succ m =>
    have h := price_small ha hd he (show 1 ≤ m by omega) le_rfl
      (bootstrap ha hd he hp (Nat.le_succ m))
    have h₂ : 8 ≤ (m:ℝ) := by exact_mod_cast (show 8 ≤ m by omega)
    have hv : 2*((m:ℝ)+1)^2 ≤ 3*((m:ℝ)*(m-1)) := by nlinarith
    rw [Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right hv (p.nn a),h]

theorem wide_price (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hn : 0 < n) (hm : 13*n^2 ≤ Fintype.card A) :
    24/25 ≤ cutoff A n ∧ u A ≤ 1/13 := by
  have h₀ : 13*(n:ℝ)^2 ≤ size A := by unfold size;exact_mod_cast hm
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu := u_pos A
  have hb : (n:ℝ)^2*u A ≤ 1/13 := by
    linarith only [mul_le_mul_of_nonneg_right h₀ hu.le,size_u A]
  have hx := le_mul_of_one_le_left hu.le (one_le_pow₀ hn' (n:=2))
  refine ⟨?_,hx.trans hb⟩
  have hs : squares (uniform A) = u A := by
    simp only [squares,uniform,sum_const,card_univ,nsmul_eq_mul]
    change size A * (u A)^2 = u A
    rw [sq,←mul_assoc,size_u,one_mul]
  have h := peak_precise (uniform A) hn
  rw [hs] at h
  rw [cutoff,le_div_iff₀ (slope_pos hn)]
  change 24/25*(Force.maxMean (uniform A) n - n*u A) ≤ _
  linarith only [h,hb,le_mul_of_one_le_left hu.le hn',hu]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.small_max
#print axioms Votes.Phase.Sparse.wide_price

