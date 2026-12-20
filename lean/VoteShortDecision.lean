import VoteShortExclusion
import VoteBinaryDecision
open Finset Function
noncomputable section
namespace Votes
namespace Rival
variable {A : Type} [Fintype A] {n : ℕ}

open Ray
variable [DecidableEq A] [Nontrivial A]

def Exact (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  TwoRegimes A n (cutoff A n) ∧
  (∀ d : ℝ, 0 ≤ d → ∃ h ∈ Set.Icc (0:ℝ) 1,
    Value A n d (trial (P A n) d h) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, trial (P A n) d t ≤ trial (P A n) d h) ∧
  (∀ d : ℝ, 0 ≤ d → d < cutoff A n → ∃! h : ℝ,
    h ∈ Set.Ioo (0:ℝ) 1 ∧ Value A n d (trial (P A n) d h))

theorem combine (hn : 0 < n) (hl : LogLoss A n) (he : Exclusion A n) : Exact A n := by
  obtain ⟨hr,hv⟩ := decision hn hl he
  exact ⟨hr,hv,fun _ => exact_below hn hl he⟩

theorem shapes (hn : 0 < n) (h : Fintype.card A = 2 ∨ n = 3 ∨ n = 4) :
    LogLoss A n ∧ Exclusion A n := by
  rcases h with hm|rfl|rfl
  · exact ⟨Binary.loss hm hn,Binary.exclusion hm hn⟩
  · exact ⟨shape_log hn (factor3 A) le_rfl,exclusion3 A⟩
  have hb : 0 ≤ (1-u A)*(2-4*u A) :=
    mul_nonneg (sub_nonneg.mpr (u_lt_one A).le) (by linarith [small_u A])
  exact ⟨shape_log hn (factor4 A) hb,exclusion4 A⟩

theorem exact (hn : 0 < n) (h : Fintype.card A = 2 ∨ n = 3 ∨ n = 4) : Exact A n :=
  combine hn (shapes hn h).1 (shapes hn h).2

theorem worst_margin (hn : 0 < n) (h : Fintype.card A = 2 ∨ n = 3 ∨ n = 4)
    {p : Dist A} {i : A} {d : ℝ} (hd : 0 ≤ d) (hc : d < cutoff A n)
    (hw : Worst (P A n) d p i) :
    ∃ z ∈ Set.Ioo (0:ℝ) 1, p.val = lead i z ∧ Value A n d (trial (P A n) d z) := by
  obtain ⟨q,j,hq⟩ := impossible_below hn (P A n) hd hc
  obtain ⟨z,hz,he⟩ := (shapes hn h).2 d hd hc.le p i hw (hq.trans_le (hw q j))
  refine ⟨z,hz,he,⟨P A n,?_⟩,fun S _ hb => trial_le hd ⟨hz.1.le,hz.2.le⟩ hb⟩
  rw [← formula i d hz.1.le hz.2.le,← he]
  exact hw

end Rival
end Votes
#print axioms Votes.Rival.exact
#print axioms Votes.Rival.worst_margin
