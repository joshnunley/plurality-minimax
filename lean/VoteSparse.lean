import VoteSparseStationary

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem obstruction (hn : 2 ≤ n) (hw : Worst (P A n) (cutoff A n) p a)
    (he : bench A (cutoff A n) < risk (P A n) p.val (cutoff A n) a) :
    Unique p a ∧ 1/4 < (n:ℝ)^2*p.val a := by
  cases n with
  | zero => omega
  | succ n =>
    have h := Nat.succ_pos n
    have hd := (cutoff_pos (A:=A) h).le
    have hu := cutoff_le_one (A:=A) h
    have hn' : 0 < n := by omega
    obtain ⟨ha,hs⟩ := (below_only hn' (middle_all hn') hd le_rfl).2 p a hw he
    refine ⟨ha,?_⟩
    by_contra! hsmall
    obtain ⟨b,hb,hba⟩ := smaller h hs
    have hne : b ≠ a := fun e => hba.ne (congrArg p.val e)
    have hr (j : A) (hj : j ≠ a) : p.val j = p.val b :=
      (flatten hn ha.leads hd hu hw hsmall hj.symm hne.symm).antisymm
        (flatten hn ha.leads hd hu hw hsmall hne.symm hj.symm)
    exact (Force.full h hb hba hr).not_ge (adjusted (transfers h) hd hw ha hne hb)

theorem conclusion (hn : 2 ≤ n)
    (h : ∀ (p : Dist A) (a : A), Worst (P A n) (cutoff A n) p a →
      bench A (cutoff A n) < risk (P A n) p.val (cutoff A n) a → Unique p a →
      (n:ℝ)^2*p.val a ≤ 1/4) : Conclusion A n := by
  have hn' : 0 < n := by omega
  constructor
  · apply assemble hn' _ (fun _ hd hu => through_cutoff hn' hd hu)
    obtain ⟨p,a,hw⟩ := worst_exists (P A n) (cutoff A n)
    intro q j
    refine (hw q j).trans ?_
    by_contra! he
    obtain ⟨ha,hb⟩ := obstruction hn hw he
    exact hb.not_ge (h p a hw he ha)
  intro d hd hu
  exact (below hn' hd hu).2.1

/-- No sample-size ceiling. The argument uses the benchmark comparison
against one ballot followed by a transfer between unequal rivals. -/
theorem large_field (hn : 9 ≤ n) (hm : 12*n^4 ≤ Fintype.card A) : Conclusion A n := by
  apply conclusion (by omega)
  intro p a _ he ha
  have hc := threshold (by omega) ha.leads he
  have h₀ : 12*(n:ℝ)^4 ≤ size A := by unfold size; exact_mod_cast hm
  linarith only [mul_le_mul_of_nonneg_left hc.le (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right h₀ (u_pos A).le,size_u A]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.obstruction
#print axioms Votes.Phase.Sparse.large_field

