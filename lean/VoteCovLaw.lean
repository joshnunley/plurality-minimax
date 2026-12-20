import VoteCovTrace

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

theorem weighted_law {q : Dist A} (hq : q.val = mix a r p.val) (j : A) (n : ℕ) :
    ∑ s : Fin n → Bool, coeff r s * (times s-(1-r)*n) * win p a s j =
      change (P A n) q (toward q a) j * (1-r) := by
  let F := fun t => law (P A n) (mix a (traceR r t) p.val) j
  have h₁ : HasDerivAt F
      (∑ s : Fin n → Bool, coeff r s * (times s-(1-r)*n) * win p a s j) 0 := by
    have he : F = fun t => ∑ s : Fin n → Bool, coeff (traceR r t) s * win p a s j :=
      funext fun t => mix_law p a _ j
    rw [he]
    exact HasDerivAt.fun_sum (A:=fun s t => coeff (traceR r t) s * win p a s j)
      fun s _ => (trace_coeff r s).mul_const _
  have h₂ : HasDerivAt F (change (P A n) q (toward q a) j * (1-r)) 0 := by
    have he : F = fun t => law (P A n) (shift q (toward q a) (t*(1-r))) j := by
      funext t
      unfold F
      rw [trace_shift hq]
    rw [he]
    have hd : HasDerivAt (fun t => law (P A n) (shift q (toward q a) t) j)
        (change (P A n) q (toward q a) j) (0*(1-r)) := by
      rw [zero_mul]
      exact law_deriv _ _ _ _
    simpa only [one_mul,Function.comp_def] using!
      (hd.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).mul_const (1-r)))
  exact h₁.unique h₂

omit [Nontrivial A] in
theorem mixed_lead {q : Dist A} (hq : q.val = mix a r p.val) (hr : 0 < r)
    (hu : r ≤ 1) (hl : Leads p a) : Leads q a := by
  intro j
  rw [hq]
  unfold mix
  refine add_le_add (mul_le_mul_of_nonneg_left (hl j) hr.le)
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hu))
  simp [pure]
  split <;> norm_num

theorem change_sign (hn : 0 < n) (hl : Leads p a) (ha : 0 < p.val a) :
    0 ≤ change (P A n) p (toward p a) a := by
  have h := total_change (P A n) (toward_tangent ha)
  rw [←sum_erase_add _ _ (mem_univ a)] at h
  have hx : ∑ j ∈ univ.erase a, change (P A n) p (toward p a) j ≤ 0 :=
    sum_nonpos fun j hj => toward_sign (transfers hn) hl j (mem_erase.mp hj).1
  linarith only [h,hx]

end Votes.Phase.Force
#print axioms Votes.Phase.Force.weighted_law
#print axioms Votes.Phase.Force.change_sign

