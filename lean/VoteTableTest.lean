import VoteTablePick

open Finset Function
noncomputable section
namespace Votes.Phase.Table
open Votes.Small Votes.Caps
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {k h l m r : ℕ} {x z y : ℝ}

/-- The scalar polynomial inequality. There are r additional unit names
and L-r zero names besides the leader, runner-up and residual name. -/
def test (n : ℕ) (r L z x : ℝ) :=
  x * base n L * ((x+1+r+z)^n - diff n r z x) ≤
  (L+3)^(n-1) * (x+1+r+z) * v n r z x

def Scalar (m n : ℕ) :=
  ∀ r : ℕ, r ≤ m-3 → ∀ z x : ℝ, 0 ≤ z → z ≤ 1 → 1 < x → test n r (m-3:ℕ) z x

theorem normal (hn : 0 < n) (hm : 3 ≤ Fintype.card A) :
    cutoff A n * base n (Fintype.card A - 3 : ℕ) = size A ^ (n-1) := by
  apply mul_left_cancel₀ (size_pos A).ne'
  rw [mul_left_comm,base_cutoff hn hm,←pow_succ',Nat.sub_add_cancel hn]

theorem tested (hn : 0 < n) (hm : 3 ≤ Fintype.card A) (hne : a ≠ b)
    {j : A} (hj : j ∈ rest b a) {R : ℝ} (hr : 0 < R) (hb : R*p.val b = 1)
    (ha : 0 < p.val a)
    (hw : ∀ i ∈ (rest b a).erase j, R*p.val i = 1 ∨ R*p.val i = 0)
    (ht : test n (units (fun i => R*p.val i) b a j) (Fintype.card A-3:ℕ)
      (R*p.val j) (R*p.val a)) :
    1 - law (P A n) p.val a + law (P A n) p.val b ≤
      cutoff A n * change (P A n) p (move b a) b := by
  let w := fun i => R*p.val i
  have hu : (↑(Fintype.card A - 3 : ℕ) : ℝ) + 3 = size A := by
    rw [Nat.cast_sub hm,size]
    norm_num
  have hs : w a + 1 + units w b a j + w j = R := by
    rw [sum_eq hne hj hw hb]
    simp only [←mul_sum,p.total,mul_one]
  have h₁ := v_eq (w:=w) hne hj hw hb hn
  have h₂ := diff_eq (w:=w) hne hj hw hb hn
  unfold w at h₁ h₂ hs
  rw [test,hu,hs,h₁,h₂,law_scale,law_scale,score_scale] at ht
  rw [mul_assoc (R^n) R (p.val b),hb,mul_one] at ht
  have hp : 0 < size A ^ (n-1) * R * p.val a * R^n := by
    have := size_pos A
    positivity
  apply le_of_mul_le_mul_left _ hp
  have he := mul_le_mul_of_nonneg_left ht (cutoff_pos (A:=A) hn).le
  rw [←mul_assoc (cutoff A n),mul_left_comm (cutoff A n) (R * p.val a),normal hn hm] at he
  linarith only [he]

end Votes.Phase.Table
#print axioms Votes.Phase.Table.tested

