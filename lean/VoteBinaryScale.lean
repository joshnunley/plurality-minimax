import VoteBinaryWallis

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

open Real

/-- The tied condition on the two-name face alone gives the small
constant used in the forced comparison. -/
theorem tied_binary_bound (hn : 41 ≤ n) (ht : Tied A n) :
    1 ≤ cutoff A n * (161/200 * √(n:ℝ)) := by
  obtain ⟨a,b,h⟩ := exists_pair_ne A
  let e : Bool ↪ A := {
    toFun := fun i => if i then a else b
    inj' := by intro i j;cases i <;> cases j <;> simp [h,Ne.symm h] }
  exact (binary_wallis (A:=Bool) (by decide) hn).trans
    (mul_le_mul_of_nonneg_right (tied_subfield e (by omega) ht) (by positivity))

theorem effective_scale (hn : 41 ≤ n) (ht : Tied A n) (hl : 0 < l) (he : l ≤ n) :
    1 ≤ ((n:ℝ)*cutoff A n/l)*(161/200*√(l:ℝ)) := by
  have h₀ : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have h₁ : 0 < (n:ℝ) := Nat.cast_pos.mpr (hl.trans_le he)
  have h₂ := Real.sqrt_le_sqrt (Nat.cast_le.mpr he : (l:ℝ) ≤ n)
  have hh := mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (sqrt_nonneg (n:ℝ)) (sqrt_nonneg (l:ℝ)))
  rw [div_mul_eq_mul_div,le_div_iff₀ h₀]
  have hm : (l:ℝ)*√(n:ℝ) ≤ (n:ℝ)*√(l:ℝ) := by
    have hg := congrArg (fun z : ℝ => z*√(n:ℝ)) (Real.mul_self_sqrt h₀.le)
    have hf := congrArg (fun z : ℝ => z*√(l:ℝ)) (Real.mul_self_sqrt h₁.le)
    linarith only [hh,hg,hf]
  linarith only [mul_le_mul_of_nonneg_left (tied_binary_bound hn ht) h₀.le,
    mul_le_mul_of_nonneg_left hm (cutoff_pos (A:=A) (hl.trans_le he)).le]

theorem need_at_n (hn : 5 ≤ n) (h : ∀ (p : Dist A) (a b : A), Profile p a b →
    NeedTie p a b n) : Tied A n := by
  intro p a b hp
  exact h p a b hp n 0 rfl hn (by norm_num;omega)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.tied_binary_bound
#print axioms Votes.Phase.Sparse.effective_scale
#print axioms Votes.Phase.Sparse.need_at_n

