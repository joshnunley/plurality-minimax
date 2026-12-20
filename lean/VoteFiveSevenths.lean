import VoteFivePressure

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem sevenths_obstruction (hn : 7 ≤ n) (hu : cutoff A (n+1+1) ≤ 3/4)
    (hw : Worst (P A (n+1+1)) (cutoff A (n+1+1)) p a)
    (he : bench A (cutoff A (n+1+1)) < risk (P A (n+1+1)) p.val (cutoff A (n+1+1)) a) :
    Unique p a ∧ 5/4 < countScale n (p.val a) := by
  have h := Nat.succ_pos (n+1)
  have hd := (cutoff_pos (A:=A) h).le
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
    (hb' j hj).antisymm (flatten_cap hn ha.leads hb' hne.symm hj.symm hd hu hw hsmall)
  exact (Force.full h hp (ha b hne) hr).not_ge (adjusted (transfers h) hd hw ha hne hp)

/-- The exact two-regime theorem for arbitrary field sizes and sample
sizes whose critical odds are at least five sevenths. -/
theorem five_sevenths (hn : 9 ≤ n) (hd : 5/7 ≤ cutoff A n) : Conclusion A n := by
  by_cases hu : 3/4 ≤ cutoff A n
  · exact three_quarters (by omega) hu
  have hdu := le_of_not_ge hu
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1+1 := ⟨n-2,by omega⟩
  constructor
  · apply assemble (by omega) _ (fun _ hl hu => through_cutoff (by omega) hl hu)
    obtain ⟨p,a,hw⟩ := worst_exists (P A (k+1+1)) (cutoff A (k+1+1))
    intro q i
    refine (hw q i).trans ?_
    by_contra! he
    obtain ⟨ha,h⟩ := sevenths_obstruction (by omega : 7 ≤ k) hdu hw he
    have hh := linear_boot ha.leads hd he (le_refl (k+1+1))
    rw [Nat.cast_succ] at hh
    unfold countScale at h
    linarith only [h,hh]
  intro d hl hu
  exact (below (by omega) hl hu).2.1

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.sevenths_obstruction
#print axioms Votes.Phase.Sparse.five_sevenths

