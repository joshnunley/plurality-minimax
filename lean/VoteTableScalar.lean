import VoteTableTest

open Finset Function
noncomputable section
namespace Votes.Phase.Table
open Votes.Small Votes.Caps
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {k h l m r : ℕ} {x z y : ℝ}

theorem packed (hn : 0 < n) (hm : 3 ≤ Fintype.card A)
    (ht : Scalar (Fintype.card A) n) : Pack.Test A n := by
  intro p a b hb hab hl hc
  have hne : a ≠ b := fun h => hab.ne (congrArg p.val h.symm)
  obtain ⟨j,hj,hw⟩ := pick hm hab hl hc
  let R := (p.val b)⁻¹
  let w := fun i => R*p.val i
  have hr : 0 < R := inv_pos.mpr hb
  have hb' : R*p.val b = 1 := inv_mul_cancel₀ hb.ne'
  have h₁ : ∀ i ∈ (rest b a).erase j, w i = 1 ∨ w i = 0 := by
    intro i hi
    unfold w
    rcases hw i hi with h|h
    · exact Or.inl (by rwa [h])
    exact Or.inr (by rw [h,mul_zero])
  have hz : 0 ≤ w j := mul_nonneg hr.le (p.nn j)
  have hu : w j ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hl j (rest_iff.mp hj).1) hr.le).trans_eq hb'
  have hx : 1 < w a := hb'.symm.trans_lt (mul_lt_mul_of_pos_left hab hr)
  have hh := ht (units w b a j) (units_le hne hj) (w j) (w a) hz hu hx
  have hd : 0 < change (P A n) p (move b a) b := by
    rw [reverse_change]
    exact neg_pos.mpr ((transfers hn).strict p a b hb hab)
  exact (tested hn hm hne hj hr hb' (hb.trans hab) h₁ hh).trans_lt
    (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (sub_pos.mpr hab)) hd)

theorem cutoff_from_scalar (hn : 0 < n)
    (ht : 3 ≤ Fintype.card A → 5 ≤ n → Scalar (Fintype.card A) n) : Conclusion A n :=
  Pack.cutoff_from_packed hn (fun hm hk => packed hn hm (ht hm hk))

end Votes.Phase.Table
#print axioms Votes.Phase.Table.packed
#print axioms Votes.Phase.Table.cutoff_from_scalar

