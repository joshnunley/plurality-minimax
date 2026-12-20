import VoteLeaderChange

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem own_sharp (ha : Leads p a) (hn : 0 < n) (hne : j ≠ k) :
    1 - (n:ℝ)*((n:ℝ)-1)/2*p.val a ≤ change (P A (n+1)) p (move j k) j := by
  have ht := avg_le p (fun x : Sample A n => own_point x hn hne)
  rw [mul_avg] at ht
  have he : avg p (fun x : Sample A n => 2 - (peak x:ℝ)) = 2 - Force.maxMean p n := by
    simp only [avg,mul_sub,sum_sub_distrib,←sum_mul,sum_mass _ p.total,one_mul,
      Force.maxMean,Force.mean]
  rw [he] at ht
  rw [P,derivative_move]
  have h₀ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hv : 0 ≤ (n:ℝ)*((n:ℝ)-1)/2 := by have := sub_nonneg.mpr h₀;positivity
  apply le_trans (b:=2-Force.maxMean p n) (by
    linarith only [peak_precise p hn,mul_le_mul_of_nonneg_left (squares_le ha) hv])
  apply ht.trans_eq
  simp only [avg,added,mul_sub,sum_sub_distrib]

theorem sample_limit (hn : 0 < n) (p : Dist A) (a : A) :
    law (P A n) p.val a ≤ n * p.val a := by
  have hx (x : Sample A n) : (plurality x).val a ≤ (count x a:ℝ) := by
    by_cases h : a ∈ winners x
    · have hc : 0 < count x a := (positive_peak hn x).trans_eq (mem_filter.mp h).2.symm
      exact (dist_le_one _ _).trans (by exact_mod_cast hc)
    rw [loser_zero h]
    positivity
  exact (avg_le p hx).trans_eq (count_mean p a n)

theorem size_limit (hn : 7 ≤ n) (hx : 0 ≤ x) (hs : countScale n x ≤ 1) :
    x ≤ 1/56 ∧ (↑(n+1+1):ℝ)*x ≤ 1/6 := by
  have h : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 56 ≤ (n:ℝ)*(n+1) := by nlinarith
  have hr : 6*((n:ℝ)+1+1) ≤ (n:ℝ)*(n+1) := by nlinarith
  unfold countScale at hs
  push_cast
  constructor <;> linarith only [hs,mul_le_mul_of_nonneg_right hl hx,mul_le_mul_of_nonneg_right hr hx]

theorem strong_rival (hn : 7 ≤ n) (hs : countScale n (p.val a) ≤ 1)
    (h : Pack.second p a j) :
    5/6*p.val j ≤ law (P A (n+1+1)) p.val j := by
  let Q := law (P A (n+1+1)) p.val
  have hc : Q a ≤ 1/6 := (sample_limit (by omega) p a).trans (size_limit hn (p.nn a) hs).2
  have hh := sum_le_sum (s:=univ.erase a) (fun i hi =>
    relative_law p (h i (mem_erase.mp hi).1) (show 0 < n+1+1 by omega))
  have he : (∑ i ∈ univ.erase a, Q i) = 1-Q a := by
    rw [eq_sub_iff_add_eq,sum_erase_add _ _ (mem_univ _),sum_law _ _ p.total]
  have hp : (∑ i ∈ univ.erase a, p.val i) = 1-p.val a := by
    rw [eq_sub_iff_add_eq,sum_erase_add _ _ (mem_univ _),Dist.total]
  rw [←mul_sum,←sum_mul,hp] at hh
  change p.val j * (∑ i ∈ univ.erase a, Q i) ≤ (1-p.val a)*Q j at hh
  rw [he] at hh
  change _ ≤ Q j
  have hj : 0 ≤ Q j := law_nn _ _ _
  linarith only [hh,mul_nonneg (p.nn a) hj,mul_le_mul_of_nonneg_left hc (p.nn j)]

theorem strong_gap (hn : 7 ≤ n) (hs : countScale n (p.val a) ≤ 1)
    (h : Pack.second p a j) (hp : p.val k < p.val j) :
    (5/6)*(p.val j-p.val k) ≤ law (P A (n+1+1)) p.val j - law (P A (n+1+1)) p.val k := by
  apply le_of_mul_le_mul_left _ ((p.nn k).trans_lt hp)
  linarith only [relative_law p hp.le (show 0<n+1+1 by omega),
    mul_le_mul_of_nonneg_right (strong_rival hn hs h) (sub_nonneg.mpr hp.le)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.strong_gap
#print axioms Votes.Phase.Sparse.own_sharp

