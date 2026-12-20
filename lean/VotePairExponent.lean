import VoteDiluteReduction

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


open Real

set_option exponentiation.threshold 640 in
set_option maxRecDepth 4000 in
theorem half_exp (he : 381/100 ≤ (m:ℝ)*x) (hx : x ≤ 1) :
    (1-x)^m ≤ 9/400 := by
  have h : 1-x ≤ exp (-x) := by linarith only [add_one_le_exp (-x)]
  apply le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hx) h m)
  rw [←exp_nat_mul,mul_neg,exp_neg]
  calc
    _ ≤ (((1:ℝ)+381/51200)^512)⁻¹ := by
      apply inv_anti₀ (by positivity)
      apply le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+381/51200)
        (by linarith only [add_one_le_exp (381/51200)] :
          (1:ℝ)+381/51200 ≤ exp (381/51200)) 512)
      rw [←exp_nat_mul,exp_le_exp]
      push_cast
      linarith only [he]
    _ ≤ _ := by norm_num

theorem two_mass_lower (e : A) (hn : 83 ≤ n)
    (hl : 1/4 ≤ n*u A) (hu : n*u A ≤ 1/2) :
    123/16 ≤ size A * countTail e n 1 := by
  have hh : countAtom e n 2 ≤ countTail e n 1 := by
    apply avg_le (uniform A)
    intro x
    split <;> split <;> first | omega | norm_num
  have ha := u_pos A
  have hb := u_lt_one A
  have hp : 1 - (n:ℝ)*u A ≤ (1-u A)^(n-2) := by
    apply le_trans _ (pow_le_pow_of_le_one (sub_nonneg.mpr hb.le)
      (sub_le_self _ ha.le) (Nat.sub_le n 2))
    simpa only [mul_neg,←sub_eq_add_neg] using
      (one_add_mul_le_pow (by linarith only [hb] : -2 ≤ -u A) n)
  have hc : 3/16 ≤ (n*u A)*(1-u A)^(n-2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hp (by linarith only [hl]))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have hs : (82:ℝ) ≤ (n:ℝ)-1 := by linarith only [show (83:ℝ) ≤ n by exact_mod_cast hn]
  have hd := mul_le_mul hs hc (by norm_num) (by linarith only [hs])
  have he := congrArg (fun t : ℝ => u A*t) (two_ballots_for e (by omega : 2 ≤ n))
  have hj := congrArg (fun t : ℝ => t * size A * countAtom e n 2) (size_u A)
  linarith only [hd,he,hj,mul_le_mul_of_nonneg_left hh (size_pos A).le]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.half_exp
#print axioms Votes.Phase.Sparse.two_mass_lower

