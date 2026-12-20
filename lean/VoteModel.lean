import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Function
noncomputable section
namespace Votes

/-! The sample space consists of ordered ballots. Rules need not be anonymous,
neutral or deterministic. All risks are in units of observed population. -/

structure Dist (A : Type) [Fintype A] where
  val : A → ℝ
  nn : ∀ i, 0 ≤ val i
  total : ∑ i, val i = 1

variable {A : Type} [Fintype A] {n : ℕ}

abbrev Sample (A : Type) (n : ℕ) := Fin n → A
abbrev Rule (A : Type) [Fintype A] (n : ℕ) := Sample A n → Dist A

def mass (p : A → ℝ) (x : Sample A n) := ∏ k, p (x k)

def law (R : Rule A n) (p : A → ℝ) (i : A) : ℝ :=
  ∑ x, mass p x * (R x).val i

theorem sum_mass (p : A → ℝ) (hp : ∑ i, p i = 1) :
    ∑ x : Sample A n, mass p x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => A) (fun _ i => p i)]
  simp [hp]

theorem mass_nn (p : Dist A) (x : Sample A n) : 0 ≤ mass p.val x :=
  prod_nonneg fun _ _ => p.nn _

theorem law_nn (R : Rule A n) (p : Dist A) (i : A) : 0 ≤ law R p.val i :=
  sum_nonneg fun x _ => mul_nonneg (mass_nn p x) ((R x).nn _)

theorem sum_law (R : Rule A n) (p : A → ℝ) (hp : ∑ i, p i = 1) :
    ∑ i, law R p i = 1 := by
  unfold law
  rw [sum_comm]
  simp_rw [← mul_sum, Dist.total, mul_one]
  exact sum_mass p hp

def risk (R : Rule A n) (p : A → ℝ) (d : ℝ) (i : A) :=
  p i - ∑ j, p j * law R p j + d * (1 - law R p i)

def Bounds (R : Rule A n) (d B : ℝ) :=
  ∀ (p : Dist A) (i : A), risk R p.val d i ≤ B

def Minimax (R : Rule A n) (d : ℝ) :=
  ∀ (S : Rule A n) (B : ℝ), Bounds S d B → Bounds R d B

def regret (R : Rule A n) (p q : Dist A) (d : ℝ) (i : A) :=
  p.val i + d * q.val i - ∑ j, (p.val j + d * q.val j) * law R p.val j

def size (A : Type) [Fintype A] : ℝ := Fintype.card A
def u (A : Type) [Fintype A] := (size A)⁻¹
def bench (A : Type) [Fintype A] (d : ℝ) := d * (1 - u A)

theorem size_pos (A : Type) [Fintype A] [Nonempty A] : 0 < size A :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem u_pos (A : Type) [Fintype A] [Nonempty A] : 0 < u A :=
  inv_pos.mpr (size_pos A)

theorem size_u (A : Type) [Fintype A] [Nonempty A] : size A * u A = 1 :=
  mul_inv_cancel₀ (size_pos A).ne'

theorem u_lt_one (A : Type) [Fintype A] [Nontrivial A] : u A < 1 := by
  have hm : 1 < size A := by
    unfold size
    exact_mod_cast Fintype.one_lt_card
  nlinarith [size_u A, size_pos A]

def uniform (A : Type) [Fintype A] [Nonempty A] : Dist A where
  val _ := u A
  nn _ := (u_pos A).le
  total := by simpa [size] using size_u A

theorem uniform_risk [Nonempty A] (R : Rule A n) (d : ℝ) (i : A) :
    risk R (uniform A).val d i = d * (1 - law R (uniform A).val i) := by
  unfold risk
  have ht := sum_law R _ (uniform A).total
  change ∑ i, law R (fun _ => u A) i = 1 at ht
  simp only [uniform, ← mul_sum, ht, mul_one, sub_self, zero_add]

theorem benchmark [Nonempty A] {R : Rule A n} {d B : ℝ}
    (h : Bounds R d B) : bench A d ≤ B := by
  have hb := sum_le_sum (s := univ) (fun i _ => h (uniform A) i)
  simp only [uniform_risk, ← mul_sum, sum_sub_distrib, sum_law R _ (uniform A).total,
    sum_const, card_univ, nsmul_eq_mul, mul_one] at hb
  change d * (size A - 1) ≤ size A * B at hb
  apply le_of_mul_le_mul_left _ (size_pos A)
  unfold bench
  calc
    _ = d * (size A - size A * u A) := by ring
    _ ≤ _ := by rw [size_u]; exact hb

variable [DecidableEq A]

def pure (i : A) : Dist A where
  val j := if i = j then 1 else 0
  nn j := by split <;> simp
  total := by simp

theorem pure_risk (R : Rule A n) (p : Dist A) (d : ℝ) (i : A) :
    regret R p (pure i) d i = risk R p.val d i := by
  simp [regret, risk, pure, add_mul, sum_add_distrib, mul_ite, ite_mul]
  ring

omit [DecidableEq A] in
theorem dist_le_one (p : Dist A) (i : A) : p.val i ≤ 1 :=
  (single_le_sum (f := p.val) (fun j _ => p.nn j) (mem_univ i)).trans_eq p.total

omit [DecidableEq A] in
theorem regret_le (R : Rule A n) (p q : Dist A) {d : ℝ} (hd : 0 ≤ d) (i : A) :
    regret R p q d i ≤ risk R p.val d i := by
  have h₁ : law R p.val i ≤ 1 :=
    dist_le_one ⟨_, law_nn R p, sum_law R _ p.total⟩ i
  have hx : d * q.val i * law R p.val i ≤ ∑ j, d * q.val j * law R p.val j :=
    single_le_sum (f := fun j => d * q.val j * law R p.val j)
      (fun j _ => mul_nonneg (mul_nonneg hd (q.nn _)) (law_nn _ _ _)) (mem_univ i)
  simp only [regret, add_mul, sum_add_distrib, risk]
  linarith [mul_nonneg (mul_nonneg hd (sub_nonneg.mpr (dist_le_one q i)))
    (sub_nonneg.mpr h₁)]

theorem reduction (R : Rule A n) {d : ℝ} (hd : 0 ≤ d) (B : ℝ) :
    Bounds R d B ↔ ∀ (p q : Dist A) (i : A), regret R p q d i ≤ B := by
  constructor
  · exact fun hb p q i => (regret_le R p q hd i).trans (hb p i)
  · intro h p i
    rw [← pure_risk]
    exact h p _ i

end Votes

#print axioms Votes.reduction
#print axioms Votes.benchmark
