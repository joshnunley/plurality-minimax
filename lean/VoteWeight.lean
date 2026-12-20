import VoteMixed
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

def gapWeight (p : Dist A) (i a : A) (x : Sample A n) :=
  p.val a * (count x i:ℝ) - p.val i * (count x a:ℝ)

omit [Nontrivial A] in
theorem scaled_tilt (p : Dist A) (i a : A) (x : Sample A n) :
    p.val i * p.val a * tilt p.val (move i a) x = mass p.val x * gapWeight p i a x := by
  have hx (j : A) : p.val j * tilt p.val (pure j).val x =
      mass p.val x * (count x j:ℝ) := by
    rw [cast_count,tilt,mul_sum,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    by_cases he : x k = j
    · subst j
      simp [pure]
      exact mul_prod_erase _ (fun l => p.val (x l)) hk
    simp [pure,he,Ne.symm he]
  have he : tilt p.val (move i a) x = tilt p.val (pure i).val x - tilt p.val (pure a).val x := by
    simp only [tilt,move,mul_sub,sum_sub_distrib]
  rw [he,gapWeight]
  linarith only [congrArg (p.val a * ·) (hx i),congrArg (p.val i * ·) (hx a)]

theorem mixed_ballot (p : Dist A) (v w : A → ℝ) (i : A) :
    mixed (n+1) i p v w =
      (n+1:ℝ) * ∑ x : Sample A n, tilt p.val v x * ballot n i w x := by
  have hd := mixed_deriv (n:=n+1) p i w v
  have hx (x : Sample A n) : HasDerivAt (fun t => mass (shift p v t) x) (tilt p.val v x) 0 := by
    refine (HasDerivAt.fun_finsetProd (u:=univ)
      (f:=fun l t => shift p v t (x l)) (f':=fun l => v (x l))
      (fun l _ => shift_deriv p v (x l))).congr_deriv ?_
    simp only [shift_zero,smul_eq_mul,tilt]
  have hb := (HasDerivAt.fun_sum (u:=univ) (A:=fun x t => mass (shift p v t) x * ballot n i w x)
    (fun x _ => (hx x).mul_const _)).const_mul (n+1:ℝ)
  simp_rw [mark_eq] at hd
  rw [←hd.unique hb]
  exact sum_congr rfl fun _ _ => by rw [bend_symm]

def statistic (p : Dist A) (s : Finset A) (i a : A) (x : Sample A n) :=
  mass p.val x * gapWeight p i a x * ballot n i (flatten s a) x

theorem local_test (ht : ∀ (p : Dist A) (s : Finset A) (i a : A),
    Votes.Small.OnFace s p → i ∈ s → a ∈ s →
    0 < p.val i → p.val i < p.val a → (∀ j ∈ s, p.val i ≤ p.val j) → Leads p a →
    0 ≤ ∑ x : Sample A n, statistic p s i a x) : LocalSign A n := by
  intro p s i a hp hi ha hb hia hmin hl
  refine ⟨mixed (n+1) i p (move i a) (flatten s a),?_,?_⟩
  · rw [mixed_ballot]
    apply mul_nonneg (by positivity)
    apply nonneg_of_mul_nonneg_right _ (mul_pos hb (hb.trans hia))
    rw [mul_sum]
    simp only [←mul_assoc,scaled_tilt]
    exact ht p s i a hp hi ha hb hia hmin hl
  have hd := mixed_deriv (n:=n+1) p i (move i a) (flatten s a)
  simp_rw [partial_eq] at hd
  exact hd

end Votes.Phase
#print axioms Votes.Phase.local_test
