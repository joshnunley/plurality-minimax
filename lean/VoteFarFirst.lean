import VoteFarAutomatic

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem count_atom_nn (e : A) (n h : ℕ) : 0 ≤ countAtom e n h :=
  sum_nonneg fun _ _ => mul_nonneg (mass_nn _ _) (by dsimp only;split <;> norm_num)

theorem first_above (e : A) {h : ℕ} (hh : h < n) :
    n * countAtom e (n-1) h ≤ size A * ↑(h+1) * countTail e n h := by
  have hv : 1 < size A := by
    unfold size
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial A)
  have he := atom_erase e hh.le
  rw [←adjacent_mass,size_others] at he
  have hl : sliceMass e n (h+1) ≤ above n h (sliceMass e n) :=
    single_le_sum (f:=sliceMass e n) (fun i _ => sliceMass_nn _ _ _)
      (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩)
  rw [mass_above] at hl
  apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr hv) (pow_pos (size_pos A) n))
  linarith only [he,mul_le_mul_of_nonneg_left hl (mul_pos (size_pos A)
    (mul_pos (sub_pos.mpr hv) (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.succ_pos h)))).le]

theorem below_eighth (e : A) (hm : 33 ≤ Fintype.card A)
    {h : ℕ} (hh : 8*(h+1) ≤ n) (hr : r ≤ 14/5) :
    2*(1+r)*countAtom e (n-1) h ≤ (size A-1)*countTail e n h := by
  have hv : 33 ≤ size A := by unfold size; exact_mod_cast hm
  have hx : (8:ℝ)*↑(h+1) ≤ n := by exact_mod_cast hh
  have hf := count_atom_nn e (n-1) h
  have hp := (count_tail_unit e n h).1
  have ht := first_above e (show h < n by omega)
  have hs : 8*countAtom e (n-1) h ≤ size A*countTail e n h := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.succ_pos h))
    linarith only [mul_le_mul_of_nonneg_right hx hf,ht]
  linarith only [hs,mul_le_mul_of_nonneg_right hr hf,mul_le_mul_of_nonneg_right hv hp,hp]

theorem wide_small_tail (e : A) [Nontrivial (others e)] (hm : 33 ≤ Fintype.card A)
    (hn : 83 ≤ n) {h : ℕ} (hr : r ≤ 14/5) (hs : size A * countTail e n h ≤ 1) :
    TailTests e n h r ∨ FarAtoms e n h := by
  rcases le_total n (8*(h+1)) with hh|hh
  · exact Or.inr (automatic_far e hm hn hh)
  exact Or.inl (Or.inl ⟨hs,below_eighth e hm hh hr⟩)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.first_above
#print axioms Votes.Phase.Sparse.wide_small_tail

