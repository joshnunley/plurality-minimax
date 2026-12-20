import VoteAscent
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {n : ℕ}

open Set
def Raise (p q : Dist A) (i : A) :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ q.val i = 1-r+r*p.val i ∧ ∀ j, j ≠ i → q.val j = r*p.val j

omit [Nonempty A] in
theorem along_raise (p : Dist A) {i : A} (hi : 0 < p.val i) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Raise p (along p hi t (Ioo_subset_Icc_self ht)) i := by
  refine ⟨1-t,sub_pos.mpr ht.2,sub_le_self _ ht.1.le,?_,?_⟩
  · simp [along,line,shift,toward,pure];ring
  · intro j hj
    simp [along,line,shift,toward,pure,hj.symm];ring

variable {p q : Dist A} {i a j : A}
omit [DecidableEq A] [Nonempty A] in
theorem Raise.pos (h : Raise p q i) (hj : 0 < p.val j) : 0 < q.val j := by
  obtain ⟨r,hr,hu,he,hv⟩ := h
  by_cases hji : j = i
  · subst j; rw [he]; exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu) (mul_pos hr hj)
  rw [hv j hji]; exact mul_pos hr hj

omit [DecidableEq A] [Nonempty A] in
theorem Raise.order (h : Raise p q i) (hj : j ≠ i) (ha : a ≠ i) :
    q.val j ≤ q.val a ↔ p.val j ≤ p.val a := by
  obtain ⟨r,hr,_,_,hv⟩ := h
  rw [hv j hj,hv a ha,mul_le_mul_iff_right₀ hr]

omit [Nonempty A] in
theorem Raise.split (h : Raise p q i) (ha : a ≠ i) (hi : 0 < p.val i)
    (hl : p.val i ≤ p.val a) (hu : q.val a ≤ q.val i) :
    ∃ z : Dist A, Raise p z i ∧ Raise z q i ∧ z.val i = z.val a := by
  obtain ⟨r,hr,_,he,hv⟩ := h
  let c := 1 + p.val a - p.val i
  have hc : 1 ≤ c := by unfold c;linarith
  have hc' : 0 < c := by linarith
  have hc₁ : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
  have hc₂ : c⁻¹ * c = 1 := inv_mul_cancel₀ hc'.ne'
  have ht : 1-c⁻¹ ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hc₁,sub_le_self _ (inv_pos.mpr hc').le⟩
  let z := along p hi _ ht
  have hz : z.val i = 1-c⁻¹+c⁻¹*p.val i := by
    simp [z,along,line,shift,toward,pure];ring
  have hzs (j : A) (hj : j ≠ i) : z.val j = c⁻¹ * p.val j := by
    simp [z,along,line,shift,toward,pure,hj.symm];ring
  refine ⟨z,⟨_,inv_pos.mpr hc',hc₁,hz,hzs⟩,⟨r*c,mul_pos hr hc',?_,?_,?_⟩,?_⟩
  · rw [hv a ha,he] at hu
    unfold c;linarith
  · rw [he,hz]
    linarith only [congrArg (fun b => r*b) hc₂,congrArg (fun b => r*b*p.val i) hc₂]
  · intro j hj
    rw [hv j hj,hzs j hj]
    linarith only [congrArg (fun b => r*b*p.val j) hc₂]
  rw [hz,hzs a ha]
  change c⁻¹*(1+p.val a-p.val i) = 1 at hc₂
  linarith only [hc₂]

theorem Raise.pivot_pos (h : Raise p q i) (ha : a ≠ i)
    (hp : 0 < pivot p n a i) : 0 < pivot q n a i := by
  have hs (z : Dist A) : pivot z n a i = ∑ x : Sample A n, mass z.val x * harm x a i := by
    simp only [pivot,law,added,harm,mul_sub,sum_sub_distrib]
  rw [hs] at hp ⊢
  have hpos' : ∃ x : Sample A n, 0 < mass p.val x * harm x a i := by
    by_contra! hno
    exact hp.not_ge (sum_nonpos (fun x _ => hno x))
  obtain ⟨x,hpos⟩ := hpos'
  have hx := Finset.mem_univ x
  have hh : 0 < harm x a i := pos_of_mul_pos_right hpos (mass_nn p x)
  have hm : 0 < mass p.val x := pos_of_mul_pos_left hpos hh.le
  have hq : 0 < mass q.val x := by
    apply prod_pos
    intro k hk
    apply h.pos
    exact (p.nn _).lt_of_ne (fun he => hm.ne' (prod_eq_zero hk he.symm))
  exact (mul_pos hq hh).trans_le (single_le_sum (f:=fun y => mass q.val y * harm y a i)
    (fun y _ => mul_nonneg (mass_nn q y) (sub_nonneg.mpr (other_vote y ha.symm))) hx)

end Votes.Phase
#print axioms Votes.Phase.Raise.split
#print axioms Votes.Phase.Raise.pivot_pos
