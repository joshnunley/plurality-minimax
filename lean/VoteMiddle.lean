import VoteTransfer

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

/-- The three-name comparison in the form used for a middle comparator.
Let A be the response of i to a unit transferred from h to i. Let B be the
negative of its response to the transfer from h to a. The inequality is
the cross-multiplied upper bound on B / (A+B). -/
def MiddleTest (R : Rule A n) :=
  ∀ (p : Dist A) (a i h : A), Leads p a → i ≠ a →
    0 < p.val h → p.val h < p.val i → (∀ j, 0 < p.val j → p.val h ≤ p.val j) →
    -change R p (move a h) i * (1 - law R p.val i + law R p.val h) ≤
      change R p (move i h) i * (law R p.val a - law R p.val h)

theorem recipient_strict {R : Rule A n} (ht : TransferSigns R) {p : Dist A}
    {i h : A} (hh : 0 < p.val h) (hi : p.val h < p.val i) :
    0 < change R p (move i h) i := by
  by_contra! hle
  have hs := total_change R (move_tangent (hh.trans hi) hh)
  have hn (j : A) (_ : j ∈ univ) : change R p (move i h) j ≤ 0 := by
    by_cases hj : j = i
    · subst j; exact hle
    exact ht.weak p i h hi.le j hj
  have hx := sum_lt_sum hn ⟨h, mem_univ h, ht.strict p i h hh hi⟩
  rw [hs, sum_const_zero] at hx
  exact lt_irrefl _ hx

omit [DecidableEq A] in
theorem nonnegative_sum_positive {f : A → ℝ} (hf : ∀ j, 0 ≤ f j)
    {h : A} (hh : 0 < f h) : 0 < ∑ j, f j :=
  lt_of_lt_of_le hh (single_le_sum (f := f) (fun j _ => hf j) (mem_univ _))

theorem move_payoff (f : A → ℝ) (a h : A) : ∑ j, move a h j * f j = f a - f h := by
  simp only [move, sub_mul, sum_sub_distrib]
  simp [pure, ite_mul]

/-- The preserving direction excludes a positive smaller share. This uses
the exact sampling polynomial even on proper faces of the simplex. -/
theorem tied_direction_min {R : Rule A n} (ht : TransferSigns R) (hm : MiddleTest R)
    {p : Dist A} {a i h : A} (ha : Leads p a) (hia : i ≠ a)
    (hh : 0 < p.val h) (hs : p.val h < p.val i) (hmin : ∀ j, 0 < p.val j → p.val h ≤ p.val j) :
    ∃ v : A → ℝ, Tangent p v ∧ change R p v i = 0 ∧
      v i - ∑ j, v j * law R p.val j - ∑ j, p.val j * change R p v j < 0 := by
  let x := change R p (move i h) i
  let y := -change R p (move a h) i
  let v := fun k => x * move a h k + y * move i h k
  have hx : 0 < x := recipient_strict ht hh hs
  have hi := ha i
  have hhi : h ≠ i := fun he => hs.ne (congrArg p.val he)
  have hy : 0 ≤ y := neg_nonneg.mpr (ht.weak p a h (ha h) i hia)
  have htang : Tangent p v := tangent_mix (move_tangent (hh.trans (hs.trans_le hi)) hh)
    (move_tangent (hh.trans hs) hh) _ _
  have hzero : change R p v i = 0 := by
    unfold v
    rw [change_mix]
    unfold x y; ring
  have hsign (j : A) (hj : j ≠ a) : change R p v j ≤ 0 := by
    by_cases hji : j = i
    · subst j; exact hzero.le
    unfold v
    rw [change_mix]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hx.le (ht.weak p a h (ha h) j hj))
      (mul_nonpos_of_nonneg_of_nonpos hy (ht.weak p i h hs.le j hji))
  have hneg : change R p v h < 0 := by
    unfold v
    rw [change_mix]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hx (ht.strict p a h hh (hs.trans_le hi)))
      (mul_nonpos_of_nonneg_of_nonpos hy (ht.weak p i h hs.le h hhi))
  have hpos : 0 < ∑ j, (p.val j - p.val a) * change R p v j :=
    nonnegative_sum_positive (h := h) (sum_at_leader p ha hsign)
      (mul_pos_of_neg_of_neg (sub_neg.mpr (hs.trans_le hi)) hneg)
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, total_change R htang,
    mul_zero, sub_zero] at hpos
  have hev : ∑ j, v j * law R p.val j =
      x * (law R p.val a - law R p.val h) + y * (law R p.val i - law R p.val h) := by
    simp only [v, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, move_payoff]
  have hvi : v i = y := by simp [v, move, pure, hia.symm, hhi]
  refine ⟨v, htang, hzero, ?_⟩
  rw [hvi, hev]
  have hc : y * (1 - law R p.val i + law R p.val h) ≤
      x * (law R p.val a - law R p.val h) := hm p a i h ha hia hh hs hmin
  linarith only [hpos, hc]

theorem tied_direction {R : Rule A n} (ht : TransferSigns R) (hm : MiddleTest R)
    {p : Dist A} {a i h : A} (ha : Leads p a) (hia : i ≠ a)
    (hh : 0 < p.val h) (hs : p.val h < p.val i) :
    ∃ v : A → ℝ, Tangent p v ∧ change R p v i = 0 ∧
      v i - ∑ j, v j * law R p.val j - ∑ j, p.val j * change R p v j < 0 := by
  let s := univ.filter (fun j => 0 < p.val j)
  have hmemb (j : A) (hj : 0 < p.val j) : j ∈ s := mem_filter.mpr ⟨mem_univ _,hj⟩
  obtain ⟨b,hb,hle⟩ := s.exists_min_image p.val ⟨h,hmemb h hh⟩
  exact tied_direction_min ht hm ha hia (mem_filter.mp hb).2
    ((hle h (hmemb h hh)).trans_lt hs) (fun j hj => hle j (hmemb j hj))

theorem middle_direction {R : Rule A n} (ht : TransferSigns R) (hm : MiddleTest R)
    {p : Dist A} {a i h : A} (ha : Leads p a) (hi : p.val i < p.val a)
    (hh : 0 < p.val h) (hs : p.val h < p.val i) :
    ∃ v : A → ℝ, Tangent p v ∧ change R p v i = 0 ∧
      v i - ∑ j, v j * law R p.val j - ∑ j, p.val j * change R p v j < 0 :=
  tied_direction ht hm ha (fun eq => hi.ne (congrArg p.val eq)) hh hs

theorem middle_excluded {R : Rule A n} (ht : TransferSigns R) (hm : MiddleTest R)
    {p : Dist A} {a i h : A} (ha : Leads p a) (hi : p.val i < p.val a)
    (hh : 0 < p.val h) (hs : p.val h < p.val i) {d : ℝ}
    (hw : Worst R d p i) : False := by
  obtain ⟨v, hv, hz, hx⟩ := middle_direction ht hm ha hi hh hs
  have he := stationary hw hv
  rw [sum_add_distrib, hz, mul_zero] at he
  linarith

end Votes

#print axioms Votes.tied_direction
#print axioms Votes.middle_direction
#print axioms Votes.middle_excluded

