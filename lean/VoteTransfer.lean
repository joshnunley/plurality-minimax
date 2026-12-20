import VotePath

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

def move (a b j : A) := (pure a).val j - (pure b).val j

def toward (p : Dist A) (a j : A) := (pure a).val j - p.val j

theorem move_tangent {p : Dist A} {a b : A} (ha : 0 < p.val a) (hb : 0 < p.val b) :
    Tangent p (move a b) := by
  constructor
  · simp only [move, sum_sub_distrib, Dist.total, sub_self]
  · intro j hj
    have h₁ : a ≠ j := fun h => ha.ne' (h ▸ hj)
    have h₂ : b ≠ j := fun h => hb.ne' (h ▸ hj)
    simp [move, pure, h₁, h₂]

theorem toward_tangent {p : Dist A} {a : A} (ha : 0 < p.val a) :
    Tangent p (toward p a) := by
  constructor
  · simp only [toward, sum_sub_distrib, Dist.total, sub_self]
  · intro j hj
    have h₁ : a ≠ j := fun h => ha.ne' (h ▸ hj)
    simp [toward, pure, h₁, hj]

omit [DecidableEq A] in
theorem tangent_mix {p : Dist A} {v w : A → ℝ} (hv : Tangent p v) (hw : Tangent p w)
    (a b : ℝ) : Tangent p (fun j => a * v j + b * w j) := by
  constructor
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hv.total, hw.total]
    ring
  · intro j hj
    rw [hv.support j hj, hw.support j hj]; ring

omit [DecidableEq A] in
theorem change_weighted (R : Rule A n) (p : Dist A) (f : A → ℝ) (v : A → A → ℝ) (j : A) :
    change R p (fun k => ∑ a, f a * v a k) j =
      ∑ a, f a * change R p (v a) j := by
  unfold change
  simp only [mul_sum]
  rw [sum_comm (f := fun a x => f a * ((∑ k, (∏ l ∈ univ.erase k, p.val (x l)) *
      v a (x k)) * (R x).val j))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, mul_sum]
  exact congrArg (fun t => t * (R x).val j) (sum_congr rfl fun k _ => by ring)

theorem change_toward (R : Rule A n) (p : Dist A) (i j : A) :
    change R p (toward p i) j = ∑ a, p.val a * change R p (move i a) j := by
  rw [← change_weighted R p p.val (move i)]
  congr 1
  funext k
  simp only [move, toward, mul_sub, sum_sub_distrib, ← sum_mul, p.total, one_mul]
  simp [pure, mul_ite]

/-- A vote shifted to a name no less popular than its donor cannot improve
any other name's winning chance. A positive donor strictly loses. -/
structure TransferSigns (R : Rule A n) : Prop where
  weak : ∀ (p : Dist A) (a b : A), p.val b ≤ p.val a → ∀ j, j ≠ a →
    change R p (move a b) j ≤ 0
  strict : ∀ (p : Dist A) (a b : A), 0 < p.val b → p.val b < p.val a →
    change R p (move a b) b < 0

theorem toward_sign {R : Rule A n} (ht : TransferSigns R) {p : Dist A} {i : A}
    (hl : Leads p i) (j : A) (hj : j ≠ i) :
    change R p (toward p i) j ≤ 0 := by
  rw [change_toward]
  exact sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos (p.nn a)
    (ht.weak p i a (hl a) j hj)

omit [DecidableEq A] in
theorem sum_at_leader (p : Dist A) {a : A} (ha : Leads p a) {w : A → ℝ}
    (hw : ∀ j, j ≠ a → w j ≤ 0) (j : A) :
    0 ≤ (p.val j - p.val a) * w j := by
  by_cases hj : j = a
  · subst j; rw [sub_self, zero_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha j)) (hw j hj)

theorem leading_necessary {R : Rule A n} (ht : TransferSigns R) {p : Dist A}
    {d : ℝ} {i : A} (hw : Worst R d p i) (hl : Leads p i) (hi : 0 < p.val i)
    (hp : welfare R p < p.val i) :
    d * change R p (toward p i) i < 1 - law R p.val i := by
  have he := stationary_base hw (toward_tangent hi) i
  have he' : ∑ j, toward p i j * law R p.val j =
      law R p.val i - welfare R p := by
    simp only [toward, sub_mul, sum_sub_distrib, welfare]
    simp [pure, ite_mul]
  rw [he', show toward p i i = 1 - p.val i by simp [toward, pure]] at he
  have hs : 0 ≤ ∑ j, (p.val j - p.val i) * change R p (toward p i) j :=
    sum_nonneg fun j _ => sum_at_leader p hl (toward_sign ht hl) j
  linarith

end Votes

#print axioms Votes.leading_necessary
