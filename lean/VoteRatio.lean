import VoteRaise
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {n : ℕ}

/-- The three probability comparisons for the shorter sample.
All denominators are cleared, and the other names may have zero share. -/
structure Ratios (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) : Prop where
  challengers : ∀ {p q : Dist A} {i a j : A}, Raise p q i → a ≠ i → j ≠ i →
    0 < p.val i → 0 < p.val j → p.val j ≤ p.val a →
    pivot p n a i * pivot q n j i ≤ pivot p n j i * pivot q n a i
  reversed : ∀ {p q : Dist A} {i a j : A}, Raise p q i → a ≠ i → j ≠ i →
    0 < p.val i → 0 < p.val j → p.val j ≤ p.val a →
    pivot p n a i * pivot q n i j ≤ pivot p n i j * pivot q n a i
  incumbents : ∀ {p q : Dist A} {i a j : A}, Raise p q i → a ≠ i → j ≠ i →
    0 < p.val j → p.val j ≤ p.val a → p.val a ≤ p.val i →
    pivot p n i a * pivot q n i j ≤ pivot p n i j * pivot q n i a

variable {p q : Dist A} {i a j : A}

theorem cross_pos {b c r s x y : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (h₁ : b * r ≤ s * c) (h₂ : c * x ≤ r * y) : b * x ≤ s * y := by
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_right h₁ hy,mul_le_mul_of_nonneg_left h₂ hb]

/-- Stop at the unique tie if the comparator passes the strongest rival. -/
theorem forward (ht : Ratios A n) (h : Raise p q i) (ha : a ≠ i) (hj : j ≠ i)
    (hi : 0 < p.val i) (hj' : 0 < p.val j) (hja : p.val j ≤ p.val a)
    (hia : p.val i ≤ p.val a) :
    pivot p n a i * pivot q n i j ≤ pivot p n i j * pivot q n i a := by
  rcases le_total (q.val i) (q.val a) with hq|hq
  · exact (ht.reversed h ha hj hi hj' hja).trans (mul_le_mul_of_nonneg_left
      (pivot_order q ha.symm hq) (loss_nn p hj))
  rcases (loss_nn (n:=n) p ha.symm).eq_or_lt with hz|hp
  · rw [←hz,zero_mul];exact mul_nonneg (loss_nn p hj) (loss_nn q ha)
  obtain ⟨z,hz,hr,he⟩ := h.split ha hi hia hq
  have heq : pivot z n a i = pivot z n i a :=
    (pivot_order z ha.symm he.le).antisymm (pivot_order z ha he.ge)
  have hc := hz.pivot_pos ha hp
  have hv := ht.incumbents hr ha hj (hz.pos hj') ((hz.order hj ha).mpr hja) he.ge
  rw [← heq] at hv
  exact cross_pos hc hp.le (loss_nn q ha) (ht.reversed hz ha hj hi hj' hja) hv

theorem backward (ht : Ratios A n) (h : Raise p q i) (ha : a ≠ i) (hj : j ≠ i)
    (hi : 0 < p.val i) (hj' : 0 < p.val j) (hja : p.val j ≤ p.val a)
    (hia : p.val i ≤ p.val a) :
    pivot p n a i * (q.val j * pivot q n j i) ≤
      pivot p n i j * (q.val a * pivot q n a i) := by
  have h₁ : p.val j * pivot p n j i ≤ p.val a * pivot p n i j := by
    rcases le_total (p.val i) (p.val j) with hl|hl
    · exact mul_le_mul hja (pivot_order p hj.symm hl) (loss_nn p hj.symm) (p.nn a)
    exact (flow p hl).trans (mul_le_mul_of_nonneg_right hia (loss_nn p hj))
  have h₂ := ht.challengers h ha hj hi hj' hja
  obtain ⟨r,hr,_,_,hv⟩ := h
  rw [hv j hj,hv a ha]
  linarith only [mul_le_mul_of_nonneg_left h₂ (mul_pos hr hj').le,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg hr.le (loss_nn (n:=n) q ha.symm))]

theorem pair_bound (hn : 0 < n) (ht : Ratios A n) (h : Raise p q i) (ha : a ≠ i) (hj : j ≠ i)
    (hi : 0 < p.val i) (hja : p.val j ≤ p.val a) (hia : p.val i ≤ p.val a) :
    pivot p n a i * pairRate q n i j ≤ pivot p n i j * pairRate q n i a := by
  unfold pairRate
  rcases (p.nn j).eq_or_lt with hz|hj'
  · obtain ⟨_,_,_,_,hv⟩ := h
    have hz' := hv j hj
    rw [← hz,mul_zero] at hz'
    rw [loss_absent hn p hj hz.symm,loss_absent hn q hj hz',hz']
    simp
  linarith only [mul_le_mul_of_nonneg_left (forward ht h ha hj hi hj' hja hia)
    (sub_nonneg.mpr (dist_le_one q i)),backward ht h ha hj hi hj' hja hia]

end Votes.Phase
#print axioms Votes.Phase.pair_bound
