import VoteRivalPressure

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem quarter_obstruction (hn : 7 ≤ n) (hw : Worst (P A (n+1+1)) (cutoff A (n+1+1)) p a)
    (he : bench A (cutoff A (n+1+1)) < risk (P A (n+1+1)) p.val (cutoff A (n+1+1)) a) :
    Unique p a ∧ 1 < countScale n (p.val a) := by
  have h := Nat.succ_pos (n+1)
  have hd := (cutoff_pos (A:=A) h).le
  have hu := cutoff_le_one (A:=A) h
  obtain ⟨ha,hs⟩ := (below_only (Nat.succ_pos n) (middle_all (Nat.succ_pos n)) hd le_rfl).2 p a hw he
  refine ⟨ha,?_⟩
  by_contra! hsmall
  obtain ⟨k,hk,hka⟩ := smaller h hs
  have hmem : k ∈ univ.erase a := mem_erase.mpr ⟨fun e => hka.ne (congrArg p.val e),mem_univ _⟩
  obtain ⟨b,hb,hmax⟩ := (univ.erase a).exists_max_image p.val ⟨k,hmem⟩
  have hne := (mem_erase.mp hb).1
  have hp := hk.trans_le (hmax k hmem)
  have hb' : Pack.second p a b := fun j hj => hmax j (mem_erase.mpr ⟨hj,mem_univ _⟩)
  have hr (j : A) (hj : j ≠ a) : p.val j = p.val b :=
    (hb' j hj).antisymm (sharp_flatten hn ha.leads hb' hne.symm hj.symm hd hu hw hsmall)
  exact (Force.full h hp (ha b hne) hr).not_ge (adjusted (transfers h) hd hw ha hne hp)

/-- The exact two-regime theorem for arbitrary field sizes and sample
sizes whose critical odds are at least three quarters. -/
theorem three_quarters (hn : 9 ≤ n) (hd : 3/4 ≤ cutoff A n) : Conclusion A n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1+1 := ⟨n-2,by omega⟩
  constructor
  · apply assemble (by omega) _ (fun _ hl hu => through_cutoff (by omega) hl hu)
    obtain ⟨p,a,hw⟩ := worst_exists (P A (k+1+1)) (cutoff A (k+1+1))
    intro q i
    refine (hw q i).trans ?_
    by_contra! he
    obtain ⟨ha,h⟩ := quarter_obstruction (by omega : 7 ≤ k) hw he
    have hh := price_bootstrap ha.leads hd he (le_refl (k+1+1))
    rw [Nat.cast_succ] at hh
    unfold countScale at h
    linarith only [h,hh]
  intro d hl hu
  exact (below (by omega) hl hu).2.1

theorem short_square (hn : 9 ≤ n)
    (hm : 3*(n-1)*(n-2) ≤ 2*(Fintype.card A-1)) : Conclusion A n := by
  apply three_quarters (by omega)
  have h₁ : 3*((n:ℝ)-1)*(n-2) ≤ 2*((Fintype.card A:ℝ)-1) := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr hm
    push_cast [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 1 ≤ Fintype.card A from Fintype.card_pos)] at hh
    exact hh
  have h₂ := mul_le_mul_of_nonneg_right h₁ (u_pos A).le
  have hs : squares (uniform A) = u A := by
    simp only [squares,uniform,sum_const,card_univ,nsmul_eq_mul]
    change size A * (u A)^2 = u A
    rw [sq,←mul_assoc,size_u,one_mul]
  have h := peak_precise (uniform A) (show 0 < n by omega)
  rw [hs] at h
  rw [cutoff,le_div_iff₀ (slope_pos (by omega))]
  change 3/4*(Force.maxMean (uniform A) n - n*u A) ≤ _
  change 3*((n:ℝ)-1)*(n-2)*u A ≤ 2*(size A - 1)*u A at h₂
  linarith only [h,h₂,size_u A]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.quarter_obstruction
#print axioms Votes.Phase.Sparse.three_quarters
#print axioms Votes.Phase.Sparse.short_square
