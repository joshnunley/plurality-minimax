import VoteCompare
import VoteTopPair
import VoteShortDecision
import VoteDecision
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

open Votes.Small

/-- Full decision statement, including the location of all below-threshold maxima. -/
def Conclusion (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  TwoRegimes A n (cutoff A n) ∧ ∀ d : ℝ, 0 ≤ d → d < cutoff A n →
    ∀ p i, Worst (P A n) d p i → Unique p i

/-- The decision problem requires only the two extreme derivative tests
and the middle comparison. The latter can be proved by the pivot ratios. -/
theorem decision (hn : 0 < n) (hm : MiddleTest (P A n))
    (hmin : MinimumBound (P A n) (cutoff A n / (size A - 1)))
    (htop : TopPair (P A n) (cutoff A n)) : Conclusion A n := by
  have hc := cutoff_pos (A:=A) hn
  have ht := from_minimum hn hc (cutoff_le_one hn) (transfers hn) hm hmin
  have hlead {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ cutoff A n) {p : Dist A} {i : A}
      (hw : Worst (P A n) d p i) (he : bench A d < risk (P A n) p.val d i) :
      Unique p i := strict_leader hn hm hw (positive_excess hd hu ht he)
  constructor
  · apply assemble hn
    · obtain ⟨p,i,hw⟩ := worst_exists (P A n) (cutoff A n)
      intro q j
      refine (hw q j).trans ?_
      by_contra! he
      exact no_positive_leader hn hc.le htop hw (hlead hc.le le_rfl hw he)
        (positive_excess hc.le le_rfl ht he)
    intro d hd hu
    exact minimax_of_exclusion hd (fun _ _ hw he => (hlead hd hu hw he).leads)
  intro d hd hu p i hw
  obtain ⟨q,j,hq⟩ := impossible_below hn (P A n) hd hu
  exact hlead hd hu.le hw (hq.trans_le (hw q j))

omit [Nontrivial A] in
theorem unique_line {p : Dist A} {i : A} {h : ℝ} (hp : p.val = lead i h)
    (hh : 0 < h) : Unique p i := by
  intro j hj
  simp [hp,lead,pure,hj.symm]
  linarith

theorem linear (hn : 0 < n)
    (hlaw : ∀ (p : Dist A) (i : A), law (P A n) p.val i = p.val i) :
    Conclusion A n := by
  have hr := tiny hn hlaw
  have he := hr.exact_cutoff
  unfold Conclusion
  rw [he]
  refine ⟨hr,?_⟩
  intro d hd hu p i hw
  obtain ⟨hv,hm⟩ := short_value hd hu.le hlaw
  have hs : risk (P A n) p.val d i = tinyValue A d := by
    have hb := hv.2 (P A n) _ hw
    obtain ⟨R,h⟩ := hv.1
    exact (hr.minimax d hd hu.le R _ h p i).antisymm hb
  exact unique_line ((hm p i).mp hs) (half_pos (sub_pos.mpr hu))

theorem initial (hn : 0 < n) (h : Fintype.card A = 2 ∨ n ≤ 4) : Conclusion A n := by
  by_cases h1 : n = 1
  · subst n; exact linear hn one_law
  by_cases h2 : n = 2
  · subst n; exact linear hn two_law
  have hs : Fintype.card A = 2 ∨ n = 3 ∨ n = 4 := by omega
  refine ⟨(Rival.exact hn hs).1, ?_⟩
  intro d hd hu p i hw
  obtain ⟨_,hz,he,_⟩ := Rival.worst_margin hn hs hd hu hw
  exact unique_line he hz.1

/-- Remaining mathematical obligations for the unrestricted result.
Here N is one less than the sample size. -/
structure Tests (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (N : ℕ) : Prop where
  ratios : Ratios A N
  minimum : MinimumBound (P A (N+1)) (cutoff A (N+1) / (size A - 1))
  leading : TopPair (P A (N+1)) (cutoff A (N+1))

theorem reduction (hn : 0 < n)
    (tests : 3 ≤ Fintype.card A → 5 ≤ n → Tests A (n-1)) : Conclusion A n := by
  by_cases h : Fintype.card A = 2 ∨ n ≤ 4
  · exact initial hn h
  have hcard : 1 < Fintype.card A := Fintype.one_lt_card
  cases n with
  | zero => omega
  | succ k =>
    have H : Tests A k := tests (by omega) (by omega)
    exact decision (Nat.succ_pos _) (middle (by omega) H.ratios) H.minimum H.leading

end Votes.Phase
#print axioms Votes.Phase.initial
#print axioms Votes.Phase.decision
#print axioms Votes.Phase.reduction
