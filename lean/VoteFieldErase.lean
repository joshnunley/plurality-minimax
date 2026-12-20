import VoteTailWideFinish

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


/-- Removing a fixed name before computing the maximum costs precisely
the mean margin divided by the field size. -/
theorem erased_cost (e : A) (n : ℕ) :
    size A * unifMean (fun x : Sample A n => (peak x:ℝ) - oppMax e (count x)) =
      gapMean A n := by
  let f := fun (i : A) (x : Sample A n) => (peak x:ℝ) - oppMax i (count x)
  have hu (i : A) : (∑ x, f i x) = ∑ x, f e x := by
    let π := Equiv.swap i e
    have hh : π i = e := Equiv.swap_apply_left _ _
    refine Fintype.sum_equiv (label π) _ _ fun x => ?_
    rw [←hh]
    simp only [f,opp_perm,peak_label]
  have h := sum_congr (s₁:=univ) rfl (fun i _ => hu i)
  rw [sum_const,card_univ,nsmul_eq_mul,←size,sum_comm,uniform_total,uniform_total A (f e),
    mul_left_comm] at h
  exact (mul_left_cancel₀ (pow_ne_zero n (size_pos A).ne') h).symm

def erasedScore (e : A) (x : Sample A n) :=
  (oppMax e (count x):ℝ) - ((n:ℝ) - count x e) * u (others e)

theorem erased_mean (e : A) [Nonempty (others e)] (n : ℕ) :
    unifMean (fun x : Sample A n => erasedScore e x) =
      slope A n - u A * gapMean A n := by
  have hg := congrArg (fun v : ℝ => u A * v) (erased_cost e n)
  rw [←mul_assoc,mul_comm (u A),size_u,one_mul] at hg
  have hu : (1 - u A)*u (others e) = u A := by
    rw [show 1 - u A = u A * size (others e) by
      rw [size_others,mul_sub,mul_one,mul_comm,size_u],mul_assoc,size_u,mul_one]
  have hc : unifMean (fun x : Sample A n => (count x e:ℝ)) = n * u A :=
    mean_count (uniform A) e n
  rw [←hg,slope]
  unfold erasedScore
  unfold unifMean at hc ⊢
  simp only [mul_sub,sum_sub_distrib,←mul_assoc,←sum_mul,sum_mass _ (uniform A).total,one_mul] at *
  linarith only [congrArg (fun r : ℝ => (n:ℝ)*r) hu,
    congrArg (fun r : ℝ => r*u (others e)) hc]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.erased_cost
#print axioms Votes.Phase.Sparse.erased_mean

