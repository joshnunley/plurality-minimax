import VoteSmallest

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

namespace Small
variable [Nonempty A] {p : Dist A} {s : Finset A} {i : A} {l e : ℝ}

theorem full_face (hn : 0 < n) (ht : TransferSigns (P A n)) (hc : MiddleTest (P A n))
    (hm : MinimumBound (P A n) l) (hl : 0 ≤ l) (he : 0 < e)
    (hr : 1 < (s.card : ℝ)) (hp : Admits (P A n) s i p)
    (hs : ∀ j ∈ s, 0 < p.val j) (hi : i ∈ s) (hbest : Best (P A n) s i l e p) :
    cost (P A n) i s.card l e p.val ≤ 0 := by
  have hq := below hr hp.2
  obtain ⟨a, _, ha⟩ := univ.exists_max_image p.val univ_nonempty
  have htop : Leads p a := fun j => ha j (mem_univ _)
  rcases (htop i).eq_or_lt with hi'|hi'
  · have hlead : Leads p i := by intro j; rw [hi']; exact htop j
    have hq' := leader_law hn hp.1 hlead
    have hw := top_equal hn hp.1 hlead hp.2
    rw [cost_eq]
    exact add_nonpos (add_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (sub_nonneg.mpr hq.le))
      (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr hq')))
      (mul_nonpos_of_nonneg_of_nonpos he.le (sub_nonpos.mpr hq.le))
  by_cases hx : ∀ j ∈ s, p.val i ≤ p.val j
  · exact (smallest_excluded hn ht hm he hr hp hs hi htop hi' hx hbest).elim
  push Not at hx
  obtain ⟨b,hb,hb'⟩ := hx
  obtain ⟨v,hv,hz,hneg⟩ := middle_direction ht hc htop hi' (hs b hb) hb'
  have hpi := hs i hi
  have hw := move_tangent (hpi.trans hi') hpi
  have hd := zero_level hr hp hbest hv hw hz (ht.strict p a i hpi hi')
  have hx : marginD (P A n) p i v < 0 := hneg
  have hn' := mul_neg_of_neg_of_pos hx (sub_pos.mpr hq)
  rw [delta, hz, mul_zero, add_zero, mul_zero, add_zero] at hd
  exact ((div_neg_of_neg_of_pos hn' (sq_pos_of_pos (sub_pos.mpr hq))).ne hd).elim

theorem absent (hn : 0 < n) (hl : 0 ≤ l) (he : 0 < e) (hu : (size A - 1) * l ≤ 1)
    (h : OnFace s p) (hi : i ∈ s) (hz : p.val i = 0) :
    cost (P A n) i s.card l e p.val ≤ 0 := by
  have hf : OnFace (s.erase i) p := by
    intro j hj
    by_cases he : j = i
    · subst j; exact hz
    exact h j (fun h' => hj (mem_erase.mpr ⟨he,h'⟩))
  have hs := welfare_lower hn hf
  have hc : ((s.erase i).card : ℝ) ≤ size A - 1 := by
    rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i,hi⟩), Nat.cast_one]
    exact sub_le_sub (Nat.cast_le.mpr (card_le_univ _)) le_rfl
  have hw : l ≤ welfare (P A n) p := by
    by_contra! hlt
    have hm : (0 : ℝ) < (s.erase i).card := by
      rcases (Nat.cast_nonneg (α := ℝ) (s.erase i).card).eq_or_lt with ha|ha
      · rw [← ha, zero_mul] at hs
        linarith
      exact ha
    linarith only [hs, mul_lt_mul_of_pos_left hlt hm, mul_le_mul_of_nonneg_right hc hl, hu]
  have hq : law (P A n) p.val i = 0 := inactive hn p hz
  rw [cost_eq, hz, hq, sub_zero, div_one]
  linarith

theorem enough_names (hn : 0 < n) (h : OnFace s p) (hi : i ∈ s)
    (hq : law (P A n) p.val i < 1) : 1 < (s.card : ℝ) := by
  have hc : 1 < s.card := by
    by_contra! ha
    have he : s = {i} := eq_singleton_iff_unique_mem.mpr
      ⟨hi, fun j hj => card_le_one.mp ha j hj i hi⟩
    have hs := law_face hn h
    rw [he, sum_singleton] at hs
    exact hq.ne hs
  exact_mod_cast hc

theorem face_bound (hn : 0 < n) (ht : TransferSigns (P A n)) (hc : MiddleTest (P A n))
    (hm : MinimumBound (P A n) l) (hl : 0 ≤ l) (he : 0 < e) (hu : (size A - 1) * l ≤ 1)
    (s : Finset A) (hi : i ∈ s) (p : Dist A) (hp : Admits (P A n) s i p)
    (hq : law (P A n) p.val i < 1) :
    cost (P A n) i s.card l e p.val ≤ 0 := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    have hr := enough_names hn hp.1 hi hq
    obtain ⟨q,hq',hb⟩ := best_exists hr hp l e
    apply (hb p hp).trans
    by_cases hi' : q.val i = 0
    · exact absent hn hl he hu hq'.1 hi hi'
    by_cases hs : ∀ j ∈ s, 0 < q.val j
    · exact full_face hn ht hc hm hl he hr hq' hs hi hb
    push Not at hs
    obtain ⟨j,hj,hj'⟩ := hs
    have hz := hj'.antisymm (q.nn j)
    have hij : i ≠ j := fun h => hi' (h.symm ▸ hz)
    have hsize : ((s.erase j).card : ℝ) ≤ s.card :=
      Nat.cast_le.mpr (card_le_card (erase_subset _ _))
    have hq'' : Admits (P A n) (s.erase j) i q := by
      constructor
      · intro k hk
        by_cases heq : k = j
        · subst k; exact hz
        exact hq'.1 k (fun ha => hk (mem_erase.mpr ⟨heq,ha⟩))
      · exact (mul_le_mul_of_nonneg_right hsize (law_nn _ _ _)).trans hq'.2
    exact (cost_decreasing _ _ _ hl hsize e).trans
      (ih (s.erase j) (erase_ssubset hj) (mem_erase.mpr ⟨hij,hi⟩) q hq'' (below hr hq'.2))

end Small
end Votes

#print axioms Votes.Small.face_bound
