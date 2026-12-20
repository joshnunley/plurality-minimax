import VoteTiny
open Finset Function
noncomputable section
namespace Votes
namespace Rival
variable {A : Type} [Fintype A] {n : ℕ}

def front (u h : ℝ) := u + (1-u)*h

variable [DecidableEq A] [Nonempty A]

omit [Nonempty A] in
theorem head (i : A) (h : ℝ) : lead i h i = front (u A) h := by
  simp [lead,pure,front];ring

theorem square_ray (i : A) {h : ℝ} (hl : 0 ≤ h) (hu : h ≤ 1) :
    squares (lineDist i h hl hu) = front (u A) h - (1-front (u A) h)*h := by
  let q := lineDist i h hl hu
  have he : squares q = (1-h)*u A + h*q.val i := by
    simpa only [squares,sq,q,lineDist] using line_dot i h q
  have hi : q.val i = front (u A) h := head i h
  rw [hi,front] at he
  rw [← show q = lineDist i h hl hu from rfl,he,front]
  ring

theorem excess_square (p : Dist A) (i : A) {h : ℝ} (hl : 0 ≤ h) (hu : h ≤ 1)
    (hs : squares p = p.val i - (1-p.val i)*h) :
    ∑ j, (p.val j - lead i h j)^2 = (1-h)*(p.val i-front (u A) h) := by
  let q := lineDist i h hl hu
  have he (j : A) : (p.val j - lead i h j)^2 =
      p.val j^2 - 2*(p.val j * lead i h j) + q.val j^2 := by
    change _ = _ + (lead i h j)^2
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,line_dot]
  change squares p - _ + squares (lineDist i h hl hu) = _
  rw [hs,square_ray,front]
  ring

theorem compress {p : Dist A} {i : A} (hi : squares p < p.val i) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ squares p = p.val i - (1-p.val i)*h ∧
      front (u A) h ≤ p.val i ∧
      (front (u A) h = p.val i → p.val = lead i h) := by
  have hw : (p.val i)^2 ≤ squares p :=
    single_le_sum (f:=fun j => (p.val j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hx : p.val i < 1 := by nlinarith [p.nn i]
  have hr := sub_pos.mpr hx
  let h := (p.val i - squares p)/(1-p.val i)
  have hp : 0 < h := div_pos (sub_pos.mpr hi) hr
  have hh : h ≤ p.val i := (div_le_iff₀ hr).mpr (by linarith only [hw])
  have hu := hh.trans_lt hx
  have hs : squares p = p.val i - (1-p.val i)*h := by
    unfold h;rw [mul_div_cancel₀ _ hr.ne'];ring
  have hd := excess_square p i hp.le hu.le hs
  refine ⟨h,hp,hu,hs,?_,?_⟩
  · have ht := (sum_nonneg (s:=univ)
      (fun j _ => sq_nonneg (p.val j-lead i h j))).trans_eq hd
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht (sub_pos.mpr hu))
  intro he
  rw [he,sub_self,mul_zero,sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hd
  funext j
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hd j (mem_univ _)))

end Rival
end Votes
#print axioms Votes.Rival.compress
