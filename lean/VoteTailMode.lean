import VoteTailAtom

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem atom_direction (e : A) (n h : ℕ) :
    size A * ((size A - 1)*↑(h+1)) *
      (countAtom e (n+1) (h+1) - countAtom e n (h+1)) =
    countAtom e n h * ((size A-1)*↑(h+1) - ↑(n-h)) := by
  linarith only [congrArg (fun t : ℝ => ((size A-1)*↑(h+1))*t) (atom_next e n h),
    atom_increment e n h]

theorem atom_sides (e : A) (n h : ℕ) :
    (n+1 ≤ Fintype.card A * (h+1) → countAtom e n (h+1) ≤ countAtom e (n+1) (h+1)) ∧
    (Fintype.card A * (h+1) ≤ n+1 → countAtom e (n+1) (h+1) ≤ countAtom e n (h+1)) := by
  have hm : 1 < Fintype.card A := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hv : 1 < size A := by unfold size;exact_mod_cast hm
  have hp : 0 < size A * ((size A-1)*↑(h+1)) :=
    mul_pos (size_pos A) (mul_pos (sub_pos.mpr hv) (Nat.cast_pos.mpr (Nat.succ_pos _)))
  have hk : (size A - 1)*↑(h+1) = (↑((Fintype.card A-1)*(h+1)):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one,size]
  have he : (Fintype.card A-1)*(h+1)+(h+1) = Fintype.card A * (h+1) := by
    rw [←Nat.succ_mul,show (Fintype.card A-1).succ = Fintype.card A by omega]
  constructor
  · intro h₀
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hp
    rw [atom_direction,hk]
    exact mul_nonneg (count_atom_nn _ _ _) (sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))
  intro h₀
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ hp
  rw [atom_direction,hk]
  exact mul_nonpos_of_nonneg_of_nonpos (count_atom_nn _ _ _) (sub_nonpos.mpr (Nat.cast_le.mpr
    (by omega)))

theorem atom_increasing (e : A) {h j : ℕ} (hn : n ≤ j) (hj : j ≤ Fintype.card A*(h+1)) :
    countAtom e n (h+1) ≤ countAtom e j (h+1) := by
  induction hn with
  | refl => exact le_rfl
  | step _ ih => exact (ih (by omega)).trans ((atom_sides e _ _).1 hj)

theorem atom_at_mode (e : A) (n h : ℕ) :
    countAtom e n (h+1) ≤ countAtom e (Fintype.card A*(h+1)) (h+1) := by
  rcases le_total n (Fintype.card A*(h+1)) with hl|hl
  · exact atom_increasing e hl le_rfl
  induction hl with
  | refl => exact le_rfl
  | step hstep ih => exact ((atom_sides e _ _).2 (Nat.le_succ_of_le hstep)).trans ih

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.atom_sides
#print axioms Votes.Phase.Sparse.atom_at_mode

