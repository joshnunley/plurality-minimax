import VoteBayes
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Instances.Real.Lemmas

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

def Worst (R : Rule A n) (d : ℝ) (p : Dist A) (i : A) :=
  Bounds R d (risk R p.val d i)

def Leads (p : Dist A) (i : A) := ∀ j, p.val j ≤ p.val i

omit [DecidableEq A] in
theorem risk_continuous (R : Rule A n) (d : ℝ) (i : A) :
    Continuous (fun p => risk R p d i) := by
  unfold risk law mass
  fun_prop

variable [Nonempty A]

omit [DecidableEq A] in
theorem worst_exists (R : Rule A n) (d : ℝ) : ∃ p i, Worst R d p i := by
  classical
  have hs : (stdSimplex ℝ A).Nonempty :=
    ⟨(uniform A).val, (uniform A).nn, (uniform A).total⟩
  have hi (i : A) : ∃ p : Dist A, ∀ q : Dist A, risk R q.val d i ≤ risk R p.val d i := by
    obtain ⟨v, hv, h⟩ := (isCompact_stdSimplex ℝ A).exists_isMaxOn hs
      (risk_continuous R d i).continuousOn
    exact ⟨⟨v, hv.1, hv.2⟩, fun q => h (show q.val ∈ stdSimplex ℝ A from ⟨q.nn, q.total⟩)⟩
  choose p hp using hi
  obtain ⟨i, _, him⟩ := univ.exists_max_image (fun j => risk R (p j).val d j) univ_nonempty
  exact ⟨p i, i, fun q j => (hp j q).trans (him j (mem_univ j))⟩

theorem minimax_of_worst {d : ℝ} (hd : 0 ≤ d) {p : Dist A} {i : A}
    (hw : Worst (plurality (n := n)) d p i) (hl : Leads p i) :
    Minimax (plurality (A := A) (n := n)) d := by
  intro S B hb q j
  exact (hw q j).trans (lead_bound hd hb p i hl)

theorem minimax_of_exclusion {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ (p : Dist A) (i : A), Worst (plurality (n := n)) d p i →
      bench A d < risk (plurality (n := n)) p.val d i → Leads p i) :
    Minimax (plurality (A := A) (n := n)) d := by
  obtain ⟨p, i, hw⟩ := worst_exists (plurality (A := A) (n := n)) d
  rcases le_or_gt (risk (plurality (n := n)) p.val d i) (bench A d) with hl|hl
  · exact fun _ _ hb q j => (hw q j).trans (hl.trans (benchmark hb))
  · exact minimax_of_worst hd hw (h p i hw hl)

end Votes

#print axioms Votes.worst_exists
#print axioms Votes.minimax_of_exclusion
