import VoteWideIncrement

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem upper_welfare (ha : Leads p a) (hn : 0 < n) :
    squares p ≤ ∑ i, p.val i * law (P A n) p.val i := by
  have h := first_compare hn ha (le_refl (0:ℝ))
  simpa only [risk,zero_mul,add_zero,sub_le_sub_iff_left] using h

theorem raise_to (ha : Leads p a) (hm : m ≤ n) :
    law (P A m) p.val a ≤ law (P A n) p.val a := by
  induction hm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (law_rises ha _)

theorem improving (ha : Leads p a) (hn : 1 ≤ n) (hs : (n:ℝ)^2*p.val a ≤ 1) :
    p.val a + ((n:ℝ)*((n:ℝ)-1)/4*p.val a)*(p.val a-squares p) ≤
      law (P A (n+1)) p.val a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n
      simpa only [Nat.cast_add,Nat.cast_zero,Nat.cast_one,zero_add,sub_self,mul_zero,zero_div,
        zero_mul,add_zero,P,one_law] using law_rises ha 1
    have hn' : 1 ≤ n := by omega
    have hu : (n:ℝ)^2*p.val a ≤ 1 := by
      apply le_trans _ hs
      have := p.nn a
      gcongr
      omega
    have h := extra ha (show 2 ≤ n+1 by omega) hs
    rw [Nat.cast_succ] at h ⊢
    linarith only [h,ih hn' hu]

theorem price (ha : Leads p a) (hd : 0 ≤ d)
    (he : bench A d < risk (P A n) p.val d a)
    (hm : 1 ≤ m) (hu : m+1 ≤ n) (hs : (m:ℝ)^2 * p.val a ≤ 1) :
    d * (1+(m:ℝ)*((m:ℝ)-1)/4*p.val a) < 1 := by
  have h₁ := (improving ha hm hs).trans (raise_to ha hu)
  have h₂ := upper_welfare ha (show 0 < n by omega)
  have h₃ := mul_le_mul_of_nonneg_left (spread_nonneg p) hd
  rw [risk] at he
  rw [bench] at he
  by_contra! h
  have h₄ := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (squares_le ha))
  linarith only [he,h₂,h₃,h₄,mul_le_mul_of_nonneg_left h₁ hd]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.improving
#print axioms Votes.Phase.Sparse.price

