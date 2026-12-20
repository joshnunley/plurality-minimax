import VoteSupportLift

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem tied_field (hn : 0 < n) (ht : Tied A n) (hp : Profile p a b)
    (hf : Flat p a) : Force.Field p a n := by
  let s := fun _ : Fin n => false
  have hs : times s = 0 := by simp [times,s]
  have ha : after p a s = maxMean p n := by
    have he (x : Sample A n) : keep a s x = x := by funext k; simp [keep,s]
    simp only [after,maxMean,he]
  have hg := flat_prize hn hf hp.2.2.1 hp.1 s
  rw [hs,ha,sub_zero,zero_mul,sub_zero] at hg
  have hc : p.val b ≤ cutoff A n * gain p a s b := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ)<n)
    rw [←mul_assoc]
    exact scale_tie hp hn le_rfl (ht p a b hp)
  have h₁ := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr (dist_le_one p a))
  have h₂ := congrArg (fun t : ℝ => cutoff A n*t) hg
  unfold Force.Field
  apply le_of_mul_le_mul_left _ (hp.2.1.trans_eq hp.2.2.1.symm)
  rw [←hp.2.2.1] at h₁
  linarith only [h₁,h₂]

section
variable {B : Type} [Fintype B] [DecidableEq B] [Nontrivial B]

omit [Nontrivial A] [DecidableEq B] in
theorem uniform_lift (e : B ↪ A) {i j : B} (h : i ≠ j) :
    Profile (liftLaw e (uniform B)) (e i) (e j) ∧ Flat (liftLaw e (uniform B)) (e i) := by
  let q := liftLaw e (uniform B)
  have ht (b : A) : q.val b = 0 ∨ q.val b = u B := by
    by_cases h : ∃ v, e v = b
    · obtain ⟨v,rfl⟩ := h
      exact Or.inr (lift_inside e _ v)
    push Not at h
    exact Or.inl (lift_outside e _ b h)
  have hf (b : A) (hb : 0 < q.val b) : q.val b = u B := (ht b).resolve_left hb.ne'
  have he : q.val (e i) = u B := lift_inside e _ i
  have hb : q.val (e j) = u B := lift_inside e _ j
  have hz : Pack.thin q (e j) = ∅ := by
    refine eq_empty_of_forall_notMem fun b hh => ?_
    obtain ⟨hl,hu⟩ := Pack.thin_iff.mp hh
    exact hu.ne ((hf b hl).trans hb.symm)
  refine ⟨⟨e.injective.ne h,(u_pos B).trans_eq hb.symm,he.trans hb.symm,?_,?_⟩,
    fun b h₀ => (hf b h₀).trans he.symm⟩
  · intro b
    change q.val b ≤ q.val (e j)
    rw [hb]
    exact (ht b).elim (fun h => h.trans_le (u_pos _).le) (fun h => h.le)
  change (Pack.thin q (e j)).card ≤ 1
  simp [hz]

theorem tied_subfield (e : B ↪ A) (hn : 0 < n) (ht : Tied A n) :
    cutoff B n ≤ cutoff A n := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne B
  obtain ⟨hp,hf⟩ := uniform_lift e hij
  have h := tied_field hn ht hp hf
  rw [Force.Field,lift_inside,lift_max] at h
  rw [cutoff,div_le_iff₀ (slope_pos hn)]
  exact h

end

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.tied_field
#print axioms Votes.Phase.Sparse.tied_subfield

