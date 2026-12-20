import VoteTieDiscard

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def WeakTest (n m : ℕ) :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] [Nontrivial B],
    3 ≤ Fintype.card B → Fintype.card B ≤ m → OneWeak B n

theorem tied_from_weak (hn : 0 < n) (h : WeakTest n m) (hm : Fintype.card A ≤ m) :
    Tied A n := by
  induction m generalizing A with
  | zero =>
    have h' := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial A)
    omega
  | succ m ih =>
    have h' := Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial A)
    by_cases h₂ : Fintype.card A = 2
    · exact tied_two hn h₂
    have h₃ : 3 ≤ Fintype.card A := by omega
    have hu := h A h₃ hm
    intro p a b hp
    rw [ordinary_response hp]
    by_cases hz : ∃ j, p.val j = 0
    · obtain ⟨j,hj⟩ := hz
      have hc := card_others j
      have : Nontrivial (others j) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      let a' : others j := ⟨a,fun he =>
        hp.2.1.ne' (hp.2.2.1.symm.trans ((congrArg p.val he).trans hj))⟩
      let b' : others j := ⟨b,fun he => hp.2.1.ne' ((congrArg p.val he).trans hj)⟩
      obtain ⟨q,rfl⟩ := discard hj
      let f := includeOthers j
      have hq := profile_down (q:=q) (i:=a') (j:=b') f hp
      have ht : Tied (others j) n :=
        ih (fun B _ _ _ hl hh => h B hl (by omega)) (by omega)
      have ht' := (ordinary_response hq).mp (ht q a' b' hq)
      change (liftLaw f q).val (f b') ≤
        cutoff A n * Force.score (liftLaw f q) (f a') (f b') n 0
      rw [lift_inside,lift_ordinary f hn]
      exact ht'.trans (mul_le_mul_of_nonneg_right (adjacent_price hn hu j)
        (by rw [score_zero];exact gain_positive hq _))
    push Not at hz
    obtain ⟨e,ha,hb,he⟩ := weak_choice hp h₃
    apply hu _ _ _ e hp ha hb
    intro j hj
    exact (hp.2.2.2.1 j).eq_or_lt.resolve_right fun hl =>
      hj (he j (Pack.thin_iff.mpr ⟨(p.nn j).lt_of_ne (hz j).symm,hl⟩))

theorem cutoff_from_weak (hn : 92 ≤ n)
    (hw : ∀ l t : ℕ, n=l+t → t^2 < l → WeakTest l (Fintype.card A)) :
    Conclusion A n := by
  apply cutoff_from_tied hn
  intro _ l t he hs
  exact tied_from_weak (by omega) (hw l t he hs) le_rfl

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.tied_from_weak
#print axioms Votes.Phase.Sparse.cutoff_from_weak

