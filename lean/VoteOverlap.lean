import VoteMax
import VoteShort
import Mathlib.Data.Fintype.Fin

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] {n : ℕ}

namespace Comparison

def harm (a b : ℝ) := 2*a*b/(a+b)

theorem hnn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ harm a b := by unfold harm;positivity

theorem hsym (a b : ℝ) : harm a b = harm b a := by unfold harm;rw [add_comm a b];ring

theorem hself {a : ℝ} (ha : 0 ≤ a) : harm a a = a := by
  rcases ha.eq_or_lt with h|h
  · simp [← h,harm]
  rw [harm,div_eq_iff (by positivity : a+a ≠ 0)];ring

theorem combine {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    2*harm a b*harm c d ≤ harm (a*c) (b*d) + harm (b*c) (a*d) := by
  rcases ha.eq_or_lt with h|ha
  · simp [← h,harm]
  rcases hb.eq_or_lt with h|hb
  · simp [← h,harm]
  rcases hc.eq_or_lt with h|hc
  · simp [← h,harm]
  rcases hd.eq_or_lt with h|hd
  · simp [← h,harm]
  have hp : 0 ≤ 2*a*b*c*d*((a*c+b*d)-(b*c+a*d))^2 := by positivity
  unfold harm
  field_simp
  nlinarith only [hp]

theorem testing {a b t v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : v^2 ≤ 1) :
    2*t*((a-b)*v) ≤ (a+b)*t^2 + (a+b) - 2*harm a b := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have h₁ : a = 0 := by linarith
    have h₂ : b = 0 := by linarith
    simp [h₁,h₂,harm]
  apply le_of_mul_le_mul_right _ h
  rw [sub_mul _ (2*harm a b), mul_assoc 2 (harm a b), harm,div_mul_cancel₀ _ h.ne']
  linarith only [sq_nonneg ((a+b)*t-(a-b)*v),
    mul_le_mul_of_nonneg_left hv (sq_nonneg (a-b))]

def overlap (p q : Dist A) (n : ℕ) :=
  ∑ x : Sample A n, harm (mass p.val x) (mass q.val x)

theorem testing_bound (R : Rule A n) (p q : Dist A) (i : A) :
    (law R p.val i - law R q.val i)^2 ≤ 1 - overlap p q n := by
  let t := law R p.val i - law R q.val i
  have h (x : Sample A n) :
      2*t*(2*(mass p.val x*(R x).val i-mass q.val x*(R x).val i)-
        (mass p.val x-mass q.val x)) ≤
      (mass p.val x+mass q.val x)*t^2 + (mass p.val x+mass q.val x) -
        2*harm (mass p.val x) (mass q.val x) := by
    have hv : (2*(R x).val i-1)^2 ≤ 1 := by
      nlinarith [mul_nonneg ((R x).nn i) (sub_nonneg.mpr (dist_le_one (R x) i))]
    apply le_trans _ (testing (t:=t) (mass_nn p x) (mass_nn q x) hv)
    exact le_of_eq (by ring)
  have hs := sum_le_sum (s := univ) (fun x _ => h x)
  simp only [← mul_sum,sum_sub_distrib,sum_add_distrib,← sum_mul,sum_mass _ p.total,
    sum_mass _ q.total] at hs
  unfold t law at *
  unfold overlap
  linarith only [hs]

def joint (p q : Dist A) := ∑ a, harm (p.val a) (q.val a)

theorem more (p : Dist A) (e : Equiv.Perm A) (he : ∀ k, e (e k) = k) (n : ℕ) :
    joint p (pull p e) * overlap p (pull p e) n ≤ overlap p (pull p e) (n+1) := by
  let q := pull p e
  let F (k : A) (x : Sample A n) := harm (p.val k * mass p.val x) (q.val k * mass q.val x)
  have hF : overlap p q (n+1) = ∑ k, ∑ x, F k x := by
    rw [overlap,← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) _ _ fun z => ?_
    simp [mass,F,Fin.prod_univ_succ]
  have hp (k : A) (x : Sample A n) :
      2*harm (p.val k) (q.val k) * harm (mass p.val x) (mass q.val x) ≤ F k x + F (e k) x := by
    have hx : q.val (e k) = p.val k := congrArg p.val (he k)
    unfold F
    rw [hx]
    exact combine (p.nn k) (q.nn k) (mass_nn p x) (mass_nn q x)
  have ht := sum_le_sum (s:=univ) (fun k _ =>
    sum_le_sum (s:=univ) (fun x _ => hp k x))
  simp only [← mul_sum, ← sum_mul,sum_add_distrib] at ht
  have hf := Equiv.sum_comp e (fun k => ∑ x, F k x)
  change (∑ k, ∑ x, F (e k) x) = ∑ k, ∑ x, F k x at hf
  rw [hf] at ht
  change joint p q * overlap p q n ≤ _
  rw [hF]
  unfold joint overlap
  linarith only [ht]

theorem tensor (p : Dist A) (e : Equiv.Perm A) (he : ∀ k, e (e k) = k) (n : ℕ) :
    joint p (pull p e) ^ n ≤ overlap p (pull p e) n := by
  induction n with
  | zero => simp [overlap,mass,harm];norm_num
  | succ n ih =>
    rw [pow_succ']
    have hn : 0 ≤ joint p (pull p e) :=
      sum_nonneg fun _ _ => hnn (p.nn _) ((pull p e).nn _)
    exact (mul_le_mul_of_nonneg_left ih hn).trans (more p e he n)

end Comparison
end Votes
#print axioms Votes.Comparison.tensor
#print axioms Votes.Comparison.testing_bound
