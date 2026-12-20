import VotePrefixShort

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

section
variable {I : Type} [Fintype I] {w : I → ℝ} {D : I → ℕ} {P₀ : ℝ}

def At (w : I → ℝ) (D : I → ℕ) (k : ℕ) := ∑ i, if D i = k then w i else 0

theorem atom_initial (h : ∀ k : ℕ, 0 < k → At w D k ≤ P₀) (hz : At w D 0 = 0) (k : ℕ) :
    (∑ i, if D i < k+1 then w i else 0) ≤ (k:ℝ)*P₀ := by
  induction k with
  | zero => simpa [Nat.lt_one_iff,At] using hz.le
  | succ k ih =>
    have hv := add_le_add ih (h (k+1) (by omega))
    rw [At,←sum_add_distrib] at hv
    rw [Nat.cast_succ,add_mul,one_mul]
    apply le_trans _ hv
    refine sum_le_sum fun i _ => ?_
    split_ifs <;> first | omega | simp

theorem atom_spread (hw : ∀ i, 0 ≤ w i)
    (h : ∀ k : ℕ, 0 < k → At w D k ≤ P₀) (hz : ∀ i, D i = 0 → w i = 0) :
    (∑ i, w i)^2 + P₀*(∑ i, w i) ≤ 2*P₀*(∑ i, (D i:ℝ)*w i) := by
  have h₀ : At w D 0 = 0 := by
    unfold At
    apply sum_eq_zero
    intro i _
    split
    · exact hz i ‹_›
    rfl
  let f : I → I → ℝ := fun i j =>
    w i * ((if D j < D i then 2*w j else 0) + (if D j = D i then w j else 0))
  have he : ∑ i, ∑ j, f i j = (∑ i, w i)^2 := by
    have hh : (∑ i, ∑ j, f i j) + (∑ j, ∑ i, f i j) = 2*(∑ i, w i)^2 := by
      rw [←sum_add_distrib,sq,mul_sum,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [←sum_add_distrib,sum_mul,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold f
      rcases lt_trichotomy (D i) (D j) with hij|hij|hij
      · simp only [if_pos hij,if_neg hij.not_gt,if_neg hij.ne,if_neg hij.ne'];ring
      · simp only [hij,lt_self_iff_false,if_false,if_true];ring
      simp only [if_pos hij,if_neg hij.not_gt,if_neg hij.ne,if_neg hij.ne'];ring
    rw [←sum_comm (f:=f)] at hh
    linarith
  rw [←he,mul_sum,←sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : D i = 0
  · simp [f,hz _ hi]
  have hh : 2*(∑ j, if D j < D i then w j else 0) + At w D (D i) + P₀ ≤
      2*P₀*(D i:ℝ) := by
    have h₁ := atom_initial h h₀ (D i-1)
    have hd : 0 < D i := Nat.pos_of_ne_zero hi
    rw [Nat.sub_add_cancel hd,Nat.cast_sub hd,Nat.cast_one] at h₁
    linarith only [h₁,h _ hd]
  have ht := mul_le_mul_of_nonneg_left hh (hw i)
  simp only [f,←mul_sum,sum_add_distrib,←mul_ite_zero]
  unfold At at ht
  linarith only [ht]

end

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.atom_spread

