import VoteResidualSize

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

variable {U : Type} [Fintype U]

/-- Abel summation over an arbitrary finite set of weighted observations. -/
theorem prefix_sum (f : U → ℝ) (d : U → ℕ) (hz : 0 ≤ x) (hu : x ≤ 1)
    (hm : ∀ i, d i ≤ m)
    (h : ∀ k : ℕ, k ≤ m → 0 ≤ ∑ i, if d i ≤ k then f i else 0) :
    0 ≤ ∑ i, x^d i*f i := by
  have he (i : U) :
      x^d i = x^m + ∑ k ∈ range m, if d i ≤ k then x^k-x^(k+1) else 0 := by
    have hv (j : ℕ) : x^min (d i) j =
        x^j + ∑ k ∈ range j, if d i ≤ k then x^k-x^(k+1) else 0 := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ]
        by_cases h₁ : d i ≤ j
        · rw [min_eq_left h₁] at ih
          rw [min_eq_left (by omega : d i ≤ j+1),if_pos h₁]
          linarith only [ih]
        rw [min_eq_right (le_of_not_ge h₁)] at ih
        rw [min_eq_right (by omega : j+1 ≤ d i),if_neg h₁]
        linarith only [ih]
    simpa only [min_eq_left (hm i)] using hv m
  have hh := h m le_rfl
  simp only [if_pos (hm _)] at hh
  simp_rw [he,add_mul,sum_mul]
  rw [sum_add_distrib,←mul_sum,sum_comm]
  refine add_nonneg (mul_nonneg (pow_nonneg hz _) hh) (sum_nonneg fun k hk => ?_)
  have ht : 0 ≤ x^k-x^(k+1) := by
    rw [pow_succ,sub_nonneg]
    exact mul_le_of_le_one_right (pow_nonneg hz _) hu
  rw [←show (x^k-x^(k+1)) * (∑ i, if d i ≤ k then f i else 0) =
      ∑ i, (if d i ≤ k then x^k-x^(k+1) else 0) * f i by
    rw [mul_sum];exact sum_congr rfl fun i _ => by split <;> simp]
  exact mul_nonneg ht (h k (mem_range.mp hk).le)

def mask (W : Finset A) (i : A) : ℝ := if i ∈ W then 1 else 0
def bonusIndex (e j : A) : ℕ := if j=e then 1 else 0
def Fits (p : Dist A) (W : Finset A) (b e : A) (z : ℝ) :=
  ∀ j, p.val j = p.val b * (mask W j * z ^ bonusIndex e j)

omit [Nontrivial A] in
theorem sample_tilt {W : Finset A} (hf : Fits p W b e r) (x : Sample A l) :
    mass p.val x = (p.val b)^l * (mass (mask W) x * r^count x e) := by
  have h : ∑ j : Fin l, bonusIndex e (x j) = count x e := by
    simp [bonusIndex,count]
  unfold mass
  rw [prod_congr rfl (fun i (_ : i ∈ univ) => hf (x i))]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,h]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.prefix_sum
#print axioms Votes.Phase.Sparse.sample_tilt

