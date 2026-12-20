import VoteMinimum
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

open Votes.Small

/-- The minimax decision up to the cutoff and the strict location of all
below-threshold worst comparisons do not require an estimate for leaders. -/
theorem below_only (hn : 0 < n) (hm : MiddleTest (P A (n+1))) {d : ℝ}
    (hd : 0 ≤ d) (hu : d ≤ cutoff A (n+1)) :
    Minimax (P A (n+1)) d ∧
    ∀ p i, Worst (P A (n+1)) d p i →
      bench A d < risk (P A (n+1)) p.val d i → Unique p i ∧ welfare (P A (n+1)) p < p.val i := by
  have h := Nat.succ_pos n
  have ht := from_minimum h (cutoff_pos h) (cutoff_le_one h) (transfers h) hm (minimum hn)
  suffices hlead : ∀ p i, Worst (P A (n+1)) d p i →
      bench A d < risk (P A (n+1)) p.val d i → Unique p i ∧ welfare (P A (n+1)) p < p.val i from
    ⟨minimax_of_exclusion hd (fun p i hw he => (hlead p i hw he).1.leads),hlead⟩
  intro p i hw he
  have hpos := positive_excess hd hu ht he
  exact ⟨strict_leader h hm hw hpos,hpos⟩

theorem ratio_rule (hn : 0 < n) (hr : Ratios A n) {d : ℝ} (hd : 0 ≤ d)
    (hu : d < cutoff A (n+1)) :
    Minimax (P A (n+1)) d ∧ ∀ p i, Worst (P A (n+1)) d p i → Unique p i := by
  obtain ⟨hm,h⟩ := below_only hn (middle hn hr) hd hu.le
  obtain ⟨q,j,hq⟩ := impossible_below (Nat.succ_pos _) (P A (n+1)) hd hu
  exact ⟨hm,fun p i hw => (h p i hw (hq.trans_le (hw q j))).1⟩

omit [Nontrivial A] in
/-- At an interior maximum on its supporting face, the gap to the second
share is available in addition to d. -/
theorem adjusted {R : Rule A n} (ht : TransferSigns R) {p : Dist A} {a b : A}
    {d : ℝ} (hd : 0 ≤ d) (hw : Worst R d p a) (ha : Unique p a)
    (hne : b ≠ a) (hb : 0 < p.val b) :
    (d + (p.val a - p.val b)) * change R p (move b a) b ≤
      1 - law R p.val a + law R p.val b := by
  have hba := ha b hne
  have he := stationary_base hw (move_tangent (hb.trans hba) hb) a
  rw [move_payoff,show move a b a = 1 by simp [move,pure,hne]] at he
  have hl := single_le_sum (f:=fun j => (p.val j-p.val a)*change R p (move a b) j)
    (fun j _ => sum_at_leader p ha.leads (fun k hk => ht.weak p a b hba.le k hk) j)
    (mem_univ b)
  rw [reverse_change R p a b b] at hl
  linarith only [he,hl,mul_le_mul_of_nonneg_left (response_bound ht p hb hba) hd]

/-- One may verify a risk bound directly on any subset of the profiles,
and use the relaxed derivative test on the rest. -/
def TopAlternative (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ (p : Dist A) (a b : A), Unique p a → b ≠ a → 0 < p.val b →
    (∀ j, j ≠ a → p.val j ≤ p.val b) →
    risk (P A n) p.val (cutoff A n) a ≤ bench A (cutoff A n) ∨
      1 - law (P A n) p.val a + law (P A n) p.val b <
        (cutoff A n + (p.val a-p.val b)) * change (P A n) p (move b a) b

theorem relax (hn : 0 < n) (h : TopPair (P A n) (cutoff A n)) : TopAlternative A n := by
  intro p a b ha hne hb hl
  right
  have hpos : 0 < change (P A n) p (move b a) b := by
    rw [reverse_change];exact neg_pos.mpr ((transfers hn).strict p a b hb (ha b hne))
  exact (h p a b ha hne hb hl).trans_lt
    (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (sub_pos.mpr (ha b hne))) hpos)

theorem sufficient (hn : 0 < n) (hm : MiddleTest (P A (n+1)))
    (ht : TopAlternative A (n+1)) : Conclusion A (n+1) := by
  have h := Nat.succ_pos n
  have hd := (cutoff_pos (A:=A) h).le
  constructor
  · apply assemble h
    · obtain ⟨p,a,hw⟩ := worst_exists (P A (n+1)) (cutoff A (n+1))
      intro q j
      refine (hw q j).trans ?_
      by_contra! he
      obtain ⟨ha,hs⟩ := (below_only hn hm hd le_rfl).2 p a hw he
      obtain ⟨k,hk,hka⟩ := smaller h hs
      have hmem : k ∈ univ.erase a := mem_erase.mpr ⟨fun e => hka.ne (congrArg p.val e),mem_univ _⟩
      obtain ⟨b,hb,hmax⟩ := (univ.erase a).exists_max_image p.val ⟨k,hmem⟩
      have hne := (mem_erase.mp hb).1
      have hp := hk.trans_le (hmax k hmem)
      exact ((ht p a b ha hne hp (fun l hl => hmax l (mem_erase.mpr ⟨hl,mem_univ _⟩))).resolve_left
        he.not_ge).not_ge (adjusted (transfers h) hd hw ha hne hp)
    exact fun _ hl hu => (below_only hn hm hl hu).1
  intro d hl hu p i hw
  obtain ⟨q,j,hq⟩ := impossible_below h (P A (n+1)) hl hu
  exact ((below_only hn hm hl hu.le).2 p i hw (hq.trans_le (hw q j))).1

end Votes.Phase
#print axioms Votes.Phase.ratio_rule
#print axioms Votes.Phase.sufficient
