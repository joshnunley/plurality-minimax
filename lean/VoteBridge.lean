import VoteSmallWin
import VoteReduction

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

namespace Small
variable [Nontrivial A]

theorem from_minimum (hn : 0 < n) {c : ℝ} (hc : 0 < c) (hu : c ≤ 1)
    (ht : TransferSigns (P A n)) (hm : MiddleTest (P A n))
    (hmin : MinimumBound (P A n) (c / (size A - 1))) :
    SmallWin (P A n) c := by
  intro p i hq
  let R := P A n
  let l := c / (size A - 1)
  have hs : 1 < size A := by unfold size; exact_mod_cast Fintype.one_lt_card
  have hl : 0 < l := div_pos hc (sub_pos.mpr hs)
  have he : (size A - 1) * l = c := mul_div_cancel₀ _ (sub_pos.mpr hs).ne'
  have hp : Admits R univ i p := by
    refine ⟨fun j hj => (hj (mem_univ j)).elim, ?_⟩
    rw [card_univ]
    exact (mul_le_mul_of_nonneg_left hq (size_pos A).le).trans_eq (size_u A)
  have hlt : law R p.val i < 1 := hq.trans_lt (u_lt_one A)
  have hb : (p.val i - welfare R p) / (1 - law R p.val i) +
      l * (1 - size A * law R p.val i) ≤ 0 := by
    by_contra! h
    let z := (p.val i - welfare R p) / (1 - law R p.val i) +
      l * (1 - size A * law R p.val i)
    have hz : 0 < z := h
    have hx := face_bound hn ht hm hmin hl.le (half_pos hz) (he.trans_le hu)
      univ (mem_univ i) p hp hlt
    rw [cost_eq, card_univ] at hx
    change z + (z / 2) * (law R p.val i - 1) ≤ 0 at hx
    linarith only [hx, hz, mul_nonneg hz.le (law_nn R p i)]
  have hle : p.val i - welfare R p ≤ l * (size A * law R p.val i - 1) *
      (1 - law R p.val i) := by
    apply (div_le_iff₀ (sub_pos.mpr hlt)).mp
    linarith only [hb]
  apply le_of_mul_le_mul_left _ (size_pos A)
  have hid : size A * (1 - u A) = size A - 1 := by rw [mul_sub, mul_one, size_u]
  have hq' : size A * (law R p.val i - u A) = size A * law R p.val i - 1 := by
    rw [mul_sub, size_u]
  rw [← mul_assoc, hid]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hs.le)
    _ = c * (size A * (law R p.val i - u A)) * (1 - law R p.val i) := by
      rw [hq', ← mul_assoc, ← mul_assoc, he]
    _ = _ := by unfold R; ring

end Small

/-- Finite test theorem for any field size. c is the proposed cutoff,
N+1 the number of observed ballots. Only the two finite inequalities and
the derivative bound on faces remain as mathematical hypotheses. -/
theorem certified_rule [Nontrivial A] {c : ℝ} (hc : 0 < c) (hu : c ≤ 1)
    (hC : CrossTest A n)
    (hD : Small.MinimumBound (plurality (A := A) (n := n+1)) (c / (size A - 1)))
    (hH : Hazard (plurality (A := A) (n := n+1)) c) :
    TwoRegimes A (n+1) c :=
  finite_reduction hc hC (Small.from_minimum (Nat.succ_pos _) hc hu
    (transfers (Nat.succ_pos _)) (cross_to_middle hC) hD) hH

end Votes

#print axioms Votes.Small.from_minimum
#print axioms Votes.certified_rule
