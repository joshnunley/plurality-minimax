import VoteOrder
import VoteHazard

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

namespace Small
def OnFace (s : Finset A) (p : Dist A) := ∀ j ∉ s, p.val j = 0
variable {p : Dist A} {s : Finset A} {a i : A}

omit [DecidableEq A] in
theorem total_face (h : OnFace s p) : ∑ j ∈ s, p.val j = 1 := by
  exact (sum_subset (subset_univ s) (fun j _ hj => h j hj)).trans p.total

variable [Nonempty A]

abbrev P (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :=
  plurality (A := A) (n := n)

theorem law_face (hn : 0 < n) (h : OnFace s p) :
    ∑ j ∈ s, law (P A n) p.val j = 1 := by
  exact (sum_subset (subset_univ s) (fun j _ hj => inactive hn p (h j hj))).trans
    (sum_law _ _ p.total)

theorem leader_law (hn : 0 < n) (h : OnFace s p) (ha : Leads p a) :
    1 ≤ (s.card : ℝ) * law (P A n) p.val a := by
  have ht := sum_le_sum (s := s) fun j _ => win_mono (n := n) p (ha j)
  rwa [law_face hn h, sum_const, nsmul_eq_mul] at ht

theorem other_max (hn : 0 < n) (h : OnFace s p) (ha : Leads p a) (hi : i ∈ s) :
    1 - law (P A n) p.val i ≤ ((s.card : ℝ) - 1) * law (P A n) p.val a := by
  have ht := sum_le_sum (s := s.erase i) fun j _ => win_mono (n := n) p (ha j)
  have he : (∑ j ∈ s.erase i, law (P A n) p.val j) = 1 - law (P A n) p.val i := by
    rw [eq_sub_iff_add_eq, sum_erase_add _ _ hi, law_face hn h]
  rw [he, sum_const, nsmul_eq_mul, card_erase_of_mem hi,
    Nat.cast_sub (card_pos.mpr ⟨i, hi⟩), Nat.cast_one] at ht
  exact ht

theorem welfare_lower (hn : 0 < n) (h : OnFace s p) :
    1 ≤ (s.card : ℝ) * welfare (P A n) p := by
  have hv : MonovaryOn (law (P A n) p.val) p.val (s : Set A) :=
    fun _ _ _ _ hlt => win_mono p hlt.le
  have ht := hv.sum_mul_sum_le_card_mul_sum
  rw [law_face hn h, total_face h, one_mul] at ht
  unfold welfare
  have he : ∑ j ∈ s, law (P A n) p.val j * p.val j =
      ∑ j, p.val j * law (P A n) p.val j := by
    rw [sum_subset (subset_univ s) (fun j _ hj => by rw [h j hj, mul_zero])]
    exact sum_congr rfl fun j _ => mul_comm _ _
  rwa [he] at ht

theorem top_equal (hn : 0 < n) (hf : OnFace s p) (hi : Leads p i)
    (hq : (s.card : ℝ) * law (P A n) p.val i ≤ 1) :
    p.val i ≤ welfare (P A n) p := by
  have he (j : A) (hj : j ∈ s) : p.val i ≤ p.val j := by
    by_contra! hn'
    have hx := sum_lt_sum (s := s)
      (fun k _ => win_mono (n := n) p (hi k)) ⟨j,hj,win_strict hn p hn'⟩
    rw [law_face hn hf, sum_const, nsmul_eq_mul] at hx
    exact hx.not_ge hq
  calc
    _ = ∑ j ∈ s, p.val i * law (P A n) p.val j := by rw [← mul_sum, law_face hn hf, mul_one]
    _ ≤ ∑ j ∈ s, p.val j * law (P A n) p.val j :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (he j hj) (law_nn _ _ _)
    _ = _ := sum_subset (subset_univ s) (fun j _ hj => by rw [hf j hj, zero_mul])

theorem min_strict (hn : 0 < n) (hf : OnFace s p) (hmin : ∀ j ∈ s, p.val i ≤ p.val j)
    (ha : a ∈ s) (hi : p.val i < p.val a) :
    (s.card : ℝ) * law (P A n) p.val i < 1 := by
  have ht := sum_lt_sum (s := s) (fun j hj => win_mono (n := n) p (hmin j hj))
    ⟨a,ha,win_strict hn p hi⟩
  rwa [law_face hn hf, sum_const, nsmul_eq_mul] at ht

end Small
end Votes

#print axioms Votes.Small.welfare_lower
