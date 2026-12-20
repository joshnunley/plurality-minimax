import VoteTailPropagation

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

open Real

theorem atom_20 (e : A) (hm : 83 ≤ Fintype.card A) (hn : n ≤ Fintype.card A)
    {h : ℕ} (hh : 2 ≤ h) : countAtom e n h ≤ 1/5 := by
  apply propagate_atom e (by norm_num) _ hh
  intro l hl
  apply le_trans (atom_increasing e (h:=1) (hl.trans hn) (by omega))
  have hu : (Fintype.card A:ℝ) ≤ 1*size A := by rw [one_mul,size]
  apply le_trans (two_ballot_bound e (by omega) hu)
  have h₀ : u A ≤ 1/83 := by
    rw [u,one_div]
    exact inv_anti₀ (by norm_num) (by unfold size;exact_mod_cast hm)
  have h₁ : 97/100 ≤ (↑(Fintype.card A-2):ℝ)*u A := by
    rw [Nat.cast_sub (by omega),Nat.cast_ofNat,←size,sub_mul,size_u]
    linarith
  have he := cap_exp_bound h₁ (by norm_num) (u_lt_one A).le
  norm_num at he
  linarith only [he]

theorem atom_quarter (e : A) (hn : 4*n ≤ Fintype.card A)
    {h : ℕ} (hh : 2 ≤ h) : countAtom e n h ≤ 1/32 := by
  apply propagate_atom e (by norm_num) _ hh
  intro l hl
  by_cases hu : 2 ≤ l
  · have hv : (l:ℝ) ≤ 1/4*size A := by
      have hq : (4:ℝ)*l ≤ size A := by unfold size;exact_mod_cast (show 4*l ≤ Fintype.card A by omega)
      linarith
    apply le_trans (two_ballot_bound e hu hv)
    have hp := pow_le_one₀ (sub_nonneg.mpr (u_lt_one A).le)
      (sub_le_self (1:ℝ) (u_pos A).le) (n:=l-2)
    linarith only [hp]
  have hz (x : Sample A l) : count x e ≠ 2 := by
    have hc : count x e ≤ l := (card_filter_le _ _).trans_eq (by simp)
    omega
  simp [countAtom,unifMean,hz]

theorem sparse_high_test (e : A) [Nontrivial (others e)] (hn : 83 ≤ n)
    (hm : n ≤ Fintype.card A) {h : ℕ} (h₂ : 2 ≤ h) (hh : h < n) (hl : n < Fintype.card A*h)
    (hr : r ≤ 14/5) (hc : Fintype.card A ≤ 4*n → r ≤ 37/20) :
    TailTests e n h r ∨ FarAtoms e n h := by
  apply wide_tail_test e (by omega) hn hh hl hr
  rcases le_total (Fintype.card A) (4*n) with hv|hv
  · linarith only [mul_le_mul_of_nonneg_right (hc hv) (count_atom_nn e (n-1) h),
      atom_20 e (by omega) (by omega : n-1 ≤ Fintype.card A) h₂]
  linarith only [mul_le_mul_of_nonneg_right hr (count_atom_nn e (n-1) h),
    atom_quarter e (by omega : 4*(n-1) ≤ Fintype.card A) h₂]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.atom_20
#print axioms Votes.Phase.Sparse.atom_quarter
#print axioms Votes.Phase.Sparse.sparse_high_test

