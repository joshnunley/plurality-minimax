import VotePriceIncrement

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem extra_sharp (ha : Leads p a) (hn : 2 ≤ n) :
    ((n:ℝ)-1)*(1-2/3*((n:ℝ)-1)^2*p.val a) * (p.val a*(p.val a-squares p)) ≤
    law (P A (n+1)) p.val a - law (P A n) p.val a := by
  rw [last_ballot]
  refine le_trans (le_of_eq ?_) (sum_le_sum (s:=univ) fun b _ => pair_sharp ha hn b)
  have he (b : A) : p.val a * p.val b * (p.val a-p.val b) =
      p.val a * (p.val a * p.val b - p.val b^2) := by ring
  simp only [he,←mul_sum,sum_sub_distrib,p.total,mul_one,squares]

def gainPoly (x : ℝ) := x/2-x^2/6

theorem raise_sharp (ha : Leads p a) (hn : 1 ≤ n) :
    p.val a + (gainPoly ((n:ℝ)*((n:ℝ)-1)*p.val a))*(p.val a-squares p) ≤
      law (P A (n+1)) p.val a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n
      simpa only [gainPoly,sq,Nat.cast_add,Nat.cast_zero,Nat.cast_one,zero_add,sub_self,mul_zero,zero_div,
        zero_mul,add_zero,P,one_law] using law_rises ha 1
    have hn' : 1 ≤ n := by omega
    have h := extra_sharp ha (show 2 ≤ n+1 by omega)
    rw [Nat.cast_succ] at h ⊢
    have h₀ := ih hn'
    unfold gainPoly at h₀ ⊢
    linarith only [h,h₀]

theorem sharp_price (ha : Leads p a) (hd : 0 ≤ d)
    (he : bench A d < risk (P A n) p.val d a)
    (hm : 1 ≤ m) (hu : m+1 ≤ n) :
    d * (1+gainPoly ((m:ℝ)*((m:ℝ)-1)*p.val a)) < 1 := by
  have h₁ := (raise_sharp ha hm).trans (raise_to ha hu)
  have h₂ := upper_welfare ha (show 0 < n by omega)
  have h₃ := mul_le_mul_of_nonneg_left (spread_nonneg p) hd
  rw [risk] at he
  rw [bench] at he
  by_contra! h
  have h₄ := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (squares_le ha))
  linarith only [he,h₂,h₃,h₄,mul_le_mul_of_nonneg_left h₁ hd]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.raise_sharp
#print axioms Votes.Phase.Sparse.sharp_price

