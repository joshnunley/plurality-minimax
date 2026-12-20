import VoteForce

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

def mean (p : Dist A) (f : Sample A n → ℝ) := ∑ x, mass p.val x * f x

def win (p : Dist A) (a : A) (s : Fin n → Bool) (b : A) :=
  mean p fun x => (plurality (keep a s x)).val b

def gain (p : Dist A) (a : A) (s : Fin n → Bool) (b : A) :=
  mean p fun x => ((count x b:ℝ) - count x a) * (plurality (keep a s x)).val b

omit [DecidableEq A] [Nontrivial A] in
theorem tilt_mean (p : Dist A) (v : A → ℝ) (f : Sample A n → ℝ) :
    HasDerivAt (fun t => ∑ x, mass (shift p v t) x * f x)
      (∑ x, tilt p.val v x * f x) 0 := by
  refine HasDerivAt.fun_sum (A:=fun x t => mass (shift p v t) x * f x)
    fun x _ => HasDerivAt.mul_const ?_ _
  refine (HasDerivAt.fun_finsetProd (u:=univ)
    (f:=fun l t => shift p v t (x l)) (f':=fun l => v (x l))
    (fun l _ => shift_deriv p v (x l))).congr_deriv ?_
  simp only [shift_zero,smul_eq_mul,tilt]

omit [Nontrivial A] in
theorem equal_tilt (hb : 0 < p.val b) (he : p.val a = p.val b) (x : Sample A n) :
    p.val b * tilt p.val (move b a) x =
      mass p.val x * ((count x b:ℝ) - count x a) := by
  have h := scaled_tilt p b a x
  rw [gapWeight,he] at h
  apply mul_left_cancel₀ hb.ne'
  linarith only [h]

theorem mix_change {q : Dist A} (hb : 0 < p.val b) (he : p.val a = p.val b)
    (hq : q.val = mix a r p.val) :
    r * p.val b * change (P A n) q (move b a) b =
    ∑ s : Fin n → Bool, coeff r s * gain p a s b := by
  let v := move b a
  have hv : Tangent p v := move_tangent hb (hb.trans_eq he.symm)
  let F := fun x : Sample A n => (plurality x).val b
  let G := fun (s : Fin n → Bool) (t : ℝ) => coeff r s *
    ∑ x : Sample A n, mass (shift p v t) x * F (keep a s x)
  have heq : (fun t => law (P A n) (shift q v (r*t)) b) =
      fun t => ∑ s, G s t := by
    funext t
    have hh : shift q v (r*t) = mix a r (shift p v t) := by
      funext j
      simp only [shift,hq,mix]
      ring
    rw [hh];exact mix_sum (shift_total hv t) a r F
  have hzero := law_deriv (P A n) q v b
  have hleft := HasDerivAt.comp (0:ℝ) (h:=fun t => r*t)
    (show HasDerivAt (fun s => law (P A n) (shift q v s) b)
      (change (P A n) q v b) (r*0) by rwa [mul_zero]) ((hasDerivAt_id' (0:ℝ)).const_mul r)
  rw [comp_def,heq,mul_one] at hleft
  have hright := HasDerivAt.fun_sum (u:=univ) (A:=G) (fun s _ =>
    (tilt_mean p v (fun x : Sample A n => F (keep a s x))).const_mul (coeff r s))
  have hx := hleft.unique hright
  calc
    _ = p.val b * (change (P A n) q v b * r) := by unfold v;ring
    _ = _ := by
      rw [hx,mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_left_comm,mul_sum]
      simp only [v,← mul_assoc,equal_tilt hb he,gain,mean,F]

end Votes.Phase.Force
#print axioms Votes.Phase.Force.mix_change

