import VoteBridgeTail

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

theorem tail_five (e : A) (h : ℕ) (hh : h+5 ≤ n) :
    ∑ i ∈ range 5, countAtom e n (h+1+i) ≤ countTail e n h := by
  apply le_of_mul_le_mul_left _ (pow_pos (size_pos A) n)
  rw [←mass_above,mul_sum]
  simp_rw [atom_words]
  have hu : Set.InjOn (fun i : ℕ => h+1+i) ↑(range 5) := by
    intro i _ j _ he;dsimp only at he;omega
  rw [←sum_image hu]
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  exact fun i _ _ => sliceMass_nn _ _ _

def FiveChecks (m : ℕ) : Prop :=
  let b : ℝ := 1/(m:ℝ)+64/1000
  ∃ q : ℝ, 0 ≤ q ∧ q*((m:ℝ)-1)*b = 1-b ∧
    2*(1+alphaSmall m)*m*b ≤ ((m:ℝ)-1)*∑ i ∈ range 5, q^i

theorem grow_atom (e : A) {b q : ℝ} (hq : 0 ≤ q)
    (he : q*(size A-1)*b = 1-b) {l : ℕ} (hl : l < n) (hb : (↑(l+1):ℝ) ≤ b*n) :
    q * countAtom e n l ≤ countAtom e n (l+1) := by
  have hm : 1 < size A := by
    unfold size;exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial A)
  apply le_of_mul_le_mul_left _ (show 0 < (size A-1)*(↑(l+1):ℝ) from
    mul_pos (sub_pos.mpr hm) (by positivity))
  rw [atom_increment,Nat.cast_sub hl.le]
  have hh := mul_le_mul_of_nonneg_left hb (mul_nonneg hq (sub_nonneg.mpr hm.le))
  have hw : q*(size A-1)*(↑(l+1):ℝ) ≤ n-(l:ℝ) := by
    push_cast at *
    linarith only [hh,congrArg (fun x : ℝ => x*n) he,hb]
  linarith only [mul_le_mul_of_nonneg_right hw (count_atom_nn e n l)]

theorem five_ratio (e : A) {h : ℕ} (hn : 1024 ≤ n) (hh : 2*h < n)
    (hx : (↑(h+1):ℝ) ≤ (1/size A+3/50)*n)
    (hc : FiveChecks (Fintype.card A)) :
    2*(1+alphaSmall (Fintype.card A))*countAtom e (n-1) h ≤
      (size A-1)*countTail e n h := by
  let b := 1/size A+64/1000
  obtain ⟨q,hq,he,hs⟩ := hc
  have hm : 1 < size A := by
    unfold size;exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial A)
  have hN : (1024:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (↑(h+5):ℝ) ≤ b*n := by unfold b;push_cast at *;linarith only [hN,hx]
  have hq' : ∀ i : ℕ, i < 5 → q^i * countAtom e n (h+1) ≤ countAtom e n (h+1+i) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) hq).trans
        (grow_atom e hq he (by omega)
          ((Nat.cast_le.mpr (by omega : h+1+i+1 ≤ h+5)).trans hb))
  have ht := (sum_le_sum fun i hi => hq' i (mem_range.mp hi)).trans
    (tail_five e h (by omega))
  rw [←sum_mul] at ht
  have hv := atom_height e (n-1) h
  rw [Nat.sub_add_cancel (by omega)] at hv
  have hl : 0 ≤ 2*(1+alphaSmall (Fintype.card A)) := by
    unfold alphaSmall;split_ifs <;> norm_num
  have hx' : (↑(h+1):ℝ) ≤ b*n := (Nat.cast_le.mpr (by omega : h+1 ≤ h+5)).trans hb
  have ha : countAtom e (n-1) h ≤ size A*b*countAtom e n (h+1) := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (by omega : 0 < n) : (0:ℝ)<n)
    linarith only [hv,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx' (size_pos A).le) (count_atom_nn e n (h+1))]
  apply (mul_le_mul_of_nonneg_left ha hl).trans
  change 2*(1+alphaSmall _)*size A*b ≤ (size A-1)*_ at hs
  linarith only [mul_le_mul_of_nonneg_right hs (count_atom_nn e n (h+1)),
    mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hm.le)]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.tail_five
#print axioms Votes.Phase.Sparse.grow_atom
#print axioms Votes.Phase.Sparse.five_ratio
