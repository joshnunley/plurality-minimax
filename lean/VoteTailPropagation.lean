import VoteTailExp

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem propagate_atom (e : A) (hr : 0 ≤ r)
    (hc : ∀ l, l ≤ n → countAtom e l 2 ≤ r) {h : ℕ} (hh : 2 ≤ h) :
    countAtom e n h ≤ r := by
  induction n generalizing h with
  | zero =>
    have hz (x : Sample A 0) : count x e = 0 := by simp [count]
    have hn : 0 ≠ h := by omega
    simp [countAtom,unifMean,hz,hn,hr]
  | succ n ih =>
    by_cases hs : h=2
    · subst h; exact hc _ le_rfl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    have hv : 1 < size A := by
      unfold size;exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial A)
    have hb : ∀ l, l ≤ n → countAtom e l 2 ≤ r := fun l hl => hc l (by omega)
    apply le_of_mul_le_mul_left _ (size_pos A)
    rw [atom_next]
    linarith only [ih hb (by omega : 2 ≤ j),
      mul_le_mul_of_nonneg_left (ih hb hh) (sub_nonneg.mpr hv.le)]

theorem atom_28 (e : A) (hm : 33 ≤ Fintype.card A) (n : ℕ) {h : ℕ} (hh : 2 ≤ h) :
    countAtom e n h ≤ 28/100 := by
  apply propagate_atom e (by norm_num) _ hh
  intro l _
  apply le_trans (atom_at_mode e l 1)
  have hu : (↑(Fintype.card A*2):ℝ) ≤ 2*size A := by rw [size,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
  apply le_trans (two_ballot_bound e (by omega) hu)
  linarith only [double_field_zero A hm]

theorem dense_wide_test (e : A) [Nontrivial (others e)] (hm : 33 ≤ Fintype.card A)
    (hn : 83 ≤ n) (hd : Fintype.card A ≤ n) {h : ℕ}
    (hh : h < n) (hl : n < Fintype.card A*h) (hr : r ≤ 17/10) :
    TailTests e n h r ∨ FarAtoms e n h := by
  have h₂ : 2 ≤ h := by
    by_contra! ht
    have := Nat.mul_le_mul_left (Fintype.card A) (show h ≤ 1 by omega)
    omega
  apply wide_tail_test e hm hn hh hl (by linarith)
  linarith only [mul_le_mul_of_nonneg_right hr (count_atom_nn e (n-1) h),
    atom_28 e hm (n-1) h₂]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.atom_28
#print axioms Votes.Phase.Sparse.dense_wide_test

