import VotePack

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

def keep (a : A) (s : Fin n → Bool) (x : Sample A n) : Sample A n :=
  fun i => if s i then a else x i

def mix (a : A) (r : ℝ) (p : A → ℝ) (j : A) := r * p j + (1-r) * (pure a).val j

def coeff (r : ℝ) (s : Fin n → Bool) := ∏ i, if s i then 1-r else r

theorem coeff_nn (hr : 0 ≤ r) (hu : r ≤ 1) (s : Fin n → Bool) :
    0 ≤ coeff r s := prod_nonneg fun _ _ => by split <;> first | exact hr | exact sub_nonneg.mpr hu

omit [Nontrivial A] in
theorem keep_mass {z : A → ℝ} (hz : ∑ j, z j = 1) (a : A) (s : Fin n → Bool) (y : Sample A n) :
    ∑ x : Sample A n, mass z x * (if keep a s x = y then (1:ℝ) else 0) =
    ∏ i, if s i then (pure a).val (y i) else z (y i) := by
  let f := fun (i : Fin n) (j : A) => z j * (if (if s i then a else j) = y i then (1:ℝ) else 0)
  have he (i : Fin n) : (if s i then (pure a).val (y i) else z (y i)) = ∑ j, f i j := by
    cases hi : s i
    · simp [f,hi]
    simp only [f,hi,↓reduceIte,← sum_mul,hz,one_mul,pure]
  simp_rw [he]
  rw [Fintype.prod_sum (κ:=fun _ : Fin n => A) f]
  refine sum_congr rfl fun x _ => ?_
  unfold f mass
  rw [prod_mul_distrib]
  by_cases h : keep a s x = y
  · rw [if_pos h]
    have hh (i : Fin n) : (if s i then a else x i) = y i := congrFun h i
    simp [hh]
  rw [if_neg h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  congr 1
  exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

omit [Nontrivial A] in
theorem keep_sum {z : A → ℝ} (hz : ∑ j, z j = 1) (a : A) (s : Fin n → Bool)
    (f : Sample A n → ℝ) :
    ∑ x : Sample A n, mass z x * f (keep a s x) =
    ∑ y : Sample A n, (∏ i, if s i then (pure a).val (y i) else z (y i)) * f y := by
  simp_rw [←keep_mass hz a s,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [Nontrivial A] in
theorem mix_sum {z : A → ℝ} (hz : ∑ j, z j = 1) (a : A) (r : ℝ) (f : Sample A n → ℝ) :
    ∑ y : Sample A n, mass (mix a r z) y * f y =
    ∑ s : Fin n → Bool, coeff r s * ∑ x : Sample A n, mass z x * f (keep a s x) := by
  simp_rw [keep_sum hz a _ f,mul_sum]
  rw [sum_comm (s:=univ (α:=Fin n → Bool))]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [←mul_assoc,←sum_mul]
  congr 1
  let g := fun (i : Fin n) (v : Bool) => (if v then 1-r else r) *
    (if v then (pure a).val (y i) else z (y i))
  have he (i : Fin n) : mix a r z (y i) = ∑ v, g i v := by
    simp [mix,g,add_comm]
  unfold mass
  simp_rw [he]
  rw [Fintype.prod_sum (κ:=fun _ : Fin n => Bool) g]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

end Votes.Phase.Force
#print axioms Votes.Phase.Force.mix_sum

