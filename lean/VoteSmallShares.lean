import VoteSwapBounds
open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] {n : ℕ}

variable [DecidableEq A] [Nonempty A]
local notation "Pl" => plurality (A := A) (n := n)

/-- A comparator that strictly beats a leading comparison must have tiny shares nearby. -/
theorem must_be_small (p : Dist A) {d : ℝ} {a b : A} (hle : p.val b ≤ p.val a)
    (h : risk Pl p.val d a < risk Pl p.val d b) :
    p.val a + p.val b < n*d^2 := by
  have hab : a ≠ b := by rintro rfl;exact (lt_irrefl _ h)
  have hs : p.val b < p.val a := by
    refine hle.lt_of_ne ?_
    intro he
    have hw : law Pl p.val a = law Pl p.val b := by
      have ht := sharp_swap (n:=n) p hab
      rw [he,sub_self] at ht
      norm_num at ht
      nlinarith
    unfold risk at h
    rw [he,hw] at h
    exact lt_irrefl _ h
  have hr : p.val a - p.val b < d * (law Pl p.val a - law Pl p.val b) := by
    unfold risk at h; linarith only [h]
  have hp : 0 < p.val a := lt_of_le_of_lt (p.nn _) hs
  have hg : (p.val a - p.val b)^2 < d^2*(law Pl p.val a - law Pl p.val b)^2 := by
    rw [← mul_pow];exact pow_lt_pow_left₀ hr (sub_nonneg.mpr hle) (by decide)
  have hpp := add_pos_of_pos_of_nonneg hp (p.nn b)
  have hx := (mul_lt_mul_of_pos_right hg hpp)
  rw [mul_assoc (d^2)] at hx
  have hy := hx.trans_le (mul_le_mul_of_nonneg_left (swap_linear (n:=n) p hab) (sq_nonneg d))
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (p.val a - p.val b))
  linarith only [hy]

theorem field_optimal {d : ℝ} (hd : 0 ≤ d) (hc : n*d^2 + d ≤ 2 * u A) :
    Minimax Pl d := by
  apply minimax_of_leading hd
  intro p b
  obtain ⟨a,_,ha⟩ := univ.exists_max_image p.val univ_nonempty
  refine ⟨p,a,fun k => ha k (mem_univ _),?_⟩
  by_contra! h
  have ht := must_be_small p (ha b (mem_univ _)) h
  have hu : u A ≤ p.val a := by
    apply le_of_mul_le_mul_left _ (size_pos A)
    rw [size_u]
    have he := sum_le_sum ha
    rw [p.total,sum_const,card_univ,nsmul_eq_mul] at he
    exact he
  have hw : law Pl p.val a ≤ 1 :=
    dist_le_one ⟨_,law_nn Pl p,sum_law Pl _ p.total⟩ _
  unfold risk at h
  linarith only [ht,h,hu,hc,mul_le_mul_of_nonneg_left hw hd,mul_nonneg hd (law_nn Pl p b)]

end Votes
#print axioms Votes.must_be_small
#print axioms Votes.field_optimal
