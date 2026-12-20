import VoteTieAdjacent

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [Nontrivial A] in
theorem discard (he : p.val e = 0) :
    ∃ q : Dist (others e), p = liftLaw (includeOthers e) q := by
  have ht : (∑ j : others e, p.val j) = 1 := by
    rw [←sum_subtype (univ.erase e) (p:=fun j => j ≠ e) (by simp) p.val]
    have h := sum_erase_add univ p.val (mem_univ e)
    rw [he,add_zero,p.total] at h
    exact h
  let q : Dist (others e) := ⟨fun j => p.val j,fun j => p.nn j,ht⟩
  have h : p.val = (liftLaw (includeOthers e) q).val := by
    funext j
    by_cases hj : j = e
    · subst j
      rw [he,lift_outside _ _ _ (fun i => i.property)]
    exact (lift_inside (includeOthers e) q ⟨j,hj⟩).symm
  have extLaw (v w : Dist A) (h : v.val = w.val) : v=w := by
    cases v
    cases w
    simp only at h
    cases h
    rfl
  exact ⟨q,extLaw _ _ h⟩

omit [Nontrivial A] in
theorem profile_down {B : Type} [Fintype B] [DecidableEq B] {q : Dist B} {i j : B}
    (f : B ↪ A) (hp : Profile (liftLaw f q) (f i) (f j)) :
    Profile q i j := by
  have h (k : B) (hk : k ∈ Pack.thin q j) :
      f k ∈ Pack.thin (liftLaw f q) (f j) := by
    simpa only [Pack.thin_iff,lift_inside] using hk
  obtain ⟨hi,hj,he,hu,hd⟩ := hp
  rw [lift_inside] at hj
  rw [lift_inside,lift_inside] at he
  refine ⟨fun h' => hi (congrArg f h'),hj,he,fun k => ?_,card_le_one.mpr ?_⟩
  · simpa only [lift_inside] using hu (f k)
  intro k hk l hl
  exact f.injective (card_le_one.mp hd _ (h k hk) _ (h l hl))

theorem tied_two (hn : 0 < n) (hm : Fintype.card A = 2) : Tied A n := by
  intro p a b hp
  have he : p.val = (uniform A).val := by
    have h := p.total
    rw [Binary.pair_sum hm hp.1] at h
    funext j
    change _ = u A
    rw [Binary.half hm]
    rcases Binary.either hm hp.1 j with rfl|rfl <;> linarith [hp.2.2.1]
  rw [ordinary_response hp]
  have hs : Force.score p a b n 0 = Force.score (uniform A) a b n 0 := by
    unfold Force.score mean
    rw [he]
  rw [hs,ordinary_uniform hn hp.1,he]
  exact le_rfl

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.discard
#print axioms Votes.Phase.Sparse.profile_down
#print axioms Votes.Phase.Sparse.tied_two

