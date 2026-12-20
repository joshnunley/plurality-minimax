import VoteCertificate
import VoteRivals
open Filter Topology

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

section Paths
omit [DecidableEq A]

def shift (p : Dist A) (v : A → ℝ) (t : ℝ) (i : A) := p.val i + t * v i

/-- A direction in the relative interior of the current supporting face. -/
structure Tangent (p : Dist A) (v : A → ℝ) : Prop where
  total : ∑ j, v j = 0
  support : ∀ j, p.val j = 0 → v j = 0

theorem shift_zero (p : Dist A) (v : A → ℝ) : shift p v 0 = p.val := by
  ext j; simp [shift]

theorem shift_deriv (p : Dist A) (v : A → ℝ) (j : A) :
    HasDerivAt (fun t => shift p v t j) (v j) 0 := by
  simpa only [one_mul, shift] using!
    (((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_add (p.val j))

theorem shift_total {p : Dist A} {v : A → ℝ} (h : Tangent p v) (t : ℝ) :
    ∑ j, shift p v t j = 1 := by
  simp only [shift, sum_add_distrib, ← mul_sum, h.total, p.total, mul_zero, add_zero]

theorem shift_valid {p : Dist A} {v : A → ℝ} (h : Tangent p v) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, 0 ≤ shift p v t j := by
  refine eventually_all.mpr fun j => ?_
  rcases (p.nn j).eq_or_lt with hj | hj
  · exact Eventually.of_forall fun t => by simp [shift, h.support j hj.symm, hj.symm]
  have he : 0 < shift p v 0 j := by rw [shift_zero]; exact hj
  exact ((shift_deriv p v j).continuousAt.eventually_const_lt he).mono fun _ h' => h'.le

/-- Differentiate the full product, including zero coordinates. -/
def change (R : Rule A n) (p : Dist A) (v : A → ℝ) (j : A) :=
  ∑ x, (∑ k, (∏ l ∈ univ.erase k, p.val (x l)) * v (x k)) * (R x).val j

theorem law_deriv (R : Rule A n) (p : Dist A) (v : A → ℝ) (j : A) :
    HasDerivAt (fun t => law R (shift p v t) j) (change R p v j) 0 := by
  refine HasDerivAt.fun_sum (A := fun x t => mass (shift p v t) x * (R x).val j)
    fun x _ => HasDerivAt.mul_const ?_ _
  refine (HasDerivAt.fun_finsetProd (u := univ)
    (f := fun k t => shift p v t (x k)) (f' := fun k => v (x k))
    (fun k _ => shift_deriv p v (x k))).congr_deriv ?_
  simp only [shift_zero, smul_eq_mul]

theorem total_change (R : Rule A n) {p : Dist A} {v : A → ℝ} (h : Tangent p v) :
    ∑ j, change R p v j = 0 := by
  have ht := HasDerivAt.fun_sum (u := univ) (A := fun j t => law R (shift p v t) j)
    (fun j _ => law_deriv R p v j)
  have he : (fun t => ∑ j, law R (shift p v t) j) = (fun _ : ℝ => (1 : ℝ)) :=
    funext fun t => sum_law R _ (shift_total h t)
  rw [he] at ht
  exact ht.unique (hasDerivAt_const _ _)

theorem change_mix (R : Rule A n) (p : Dist A) (a b : ℝ) (v w : A → ℝ) (j : A) :
    change R p (fun k => a * v k + b * w k) j =
      a * change R p v j + b * change R p w j := by
  unfold change
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul, mul_sum, mul_sum, ← sum_add_distrib]
  exact congrArg (fun t => t * (R x).val j) (sum_congr rfl fun k _ => by ring)

theorem stationary {R : Rule A n} {p : Dist A} {i : A} {d : ℝ}
    (hw : Worst R d p i) {v : A → ℝ} (hv : Tangent p v) :
    v i - ∑ j, (v j * law R p.val j + p.val j * change R p v j) -
      d * change R p v i = 0 := by
  have hx (j : A) := (shift_deriv p v j).fun_mul (law_deriv R p v j)
  have ht := HasDerivAt.fun_sum (u := univ)
    (A := fun j t => shift p v t j * law R (shift p v t) j) (fun j _ => hx j)
  have hm : IsLocalMax (fun t => risk R (shift p v t) d i) 0 := by
    filter_upwards [shift_valid hv] with t ok
    simp only [shift_zero]
    exact hw ⟨_, ok, shift_total hv t⟩ i
  have hd := ((shift_deriv p v i).sub ht).add
    (((law_deriv R p v i).const_sub 1).const_mul d)
  have hs := hm.hasDerivAt_eq_zero hd
  simp only [shift_zero, mul_neg, sub_eq_add_neg] at hs ⊢
  exact hs

theorem stationary_base {R : Rule A n} {p : Dist A} {i : A} {d : ℝ}
    (hw : Worst R d p i) {v : A → ℝ} (hv : Tangent p v) (a : A) :
    v i - ∑ j, v j * law R p.val j - d * change R p v i =
      ∑ j, (p.val j - p.val a) * change R p v j := by
  have hs := stationary hw hv
  rw [sum_add_distrib] at hs
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, total_change R hv, mul_zero, sub_zero]
  linarith

end Paths
end Votes

#print axioms Votes.stationary_base
