import VoteBoxes
import VoteTilt

open Finset Function
noncomputable section
namespace Votes.Caps

theorem mean_t (x : ℝ) : T (fun _ => x) = x/2 := by
  have ht : avg (fun s => s) = 1/2 := by
    simpa using (show avg (fun s => s^1) = 1/2 by rw [avg_power];norm_num)
  rw [T,avg_right,ht];ring

theorem mean_b (x : ℝ) : B (fun _ => x) = x/2 := by
  have h : avg (fun _ => x) = x := by simp [avg]
  have he := mean_t x
  unfold T at he
  simp only [B,sub_mul,one_mul]
  rw [avg_sub continuous_const (show Continuous (fun t : ℝ => t*x) from
    continuous_id.mul continuous_const),h,he]
  ring

namespace Boxes
variable {A : Type} (q : Boxes A) {k l g u v i j b : ℕ} {s t : ℝ}

theorem earlier (h : l < k) (hj : j < k) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hi : 3*k ≤ u+3*j) (hu : u + 3*l ≤ b+1 + 3*k)
    (hsum : 3*k+b+1 = u+v+3*j) :
    q.F j 0 1 * q.F l (b+1) t ≤ q.F k u s * q.F l v t := by
  have hv : q.F j 0 1 ≤ q.F k (3*k-3*j) s := by
    unfold F residuals
    rw [show (q.n:ℤ)-3*(j:ℤ)+(0:ℕ) = (q.n:ℤ)-3*(k:ℤ)+((3*k-3*j:ℕ):ℤ) by omega]
    exact (ways_le q.nn (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩) hs
      (show Before j 1 k s from Or.inl hj) q.S).mono _
  exact (mul_le_mul_of_nonneg_right hv (q.fnn _ _ ht)).trans
    (q.trade h hs ht (by omega) hu (by omega))

theorem mixed_credit (h : l < k) (hj : j < k) (hl : l ≤ j)
    (he : 3*k+b=g+3*j) :
    q.W j l b ≤ T (q.F k g) * TB (q.F l 1) ∧
    2 * q.W j l b ≤ B (q.F k (g+1)) * TT (q.F l 0) := by
  let X := fun _ : ℝ => q.F j 0 1
  have hx : PolyNN X := PolyNN.const ((q.poly j 0).nn zero_le_one)
  have hy := q.poly l (b+1)
  have h₁ : T X * TB (q.F l (b+1)) ≤ T (q.F k g) * TB (q.F l 1) := by
    refine avg_prod_le hx.ct hy.ctb (q.poly _ _).ct (q.poly _ _).ctb ?_
    intro s hs t ht
    unfold X
    have hp := q.earlier (u:=g) (v:=1) (b:=b) h hj hs ht (by omega) (by omega) (by omega)
    linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg hs.1
      (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)))]
  have h₂ : B X * TT (q.F l (b+1)) ≤ B (q.F k (g+1)) * TT (q.F l 0) := by
    refine avg_prod_le hx.cb hy.ctt (q.poly _ _).cb (q.poly _ _).ctt ?_
    intro s hs t ht
    unfold X
    have hp := q.earlier (u:=g+1) (v:=0) (b:=b) h hj hs ht (by omega) (by omega) (by omega)
    linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg (sub_nonneg.mpr hs.2)
      (sq_nonneg t))]
  unfold X at h₁ h₂
  rw [mean_t] at h₁
  rw [mean_b] at h₂
  have hn := (q.poly j 0).nn zero_le_one
  unfold W
  exact ⟨by linarith only [h₁,mul_le_mul_of_nonneg_left (estimates hy).2.1 hn],
    by linarith only [h₂,mul_le_mul_of_nonneg_left (estimates hy).2.2.1 hn]⟩

theorem reserve_credit (hl : l ≤ j) (hj : j ≤ k) (hb : 1 ≤ b) (he : 3*k+b=g+3*j) :
    3 * q.W j l b ≤ B (q.F (k+1) (g+2)) * B (q.F l 2) := by
  have hx := PolyNN.const (show 0 ≤ q.F j 0 1 from (q.poly _ _).nn zero_le_one)
  have hy := q.poly l (b+1)
  rw [W,show 3*(q.F j 0 1 * B (q.F l (b+1))/6) = B (fun _ => q.F j 0 1) *
    B (q.F l (b+1)) by rw [mean_b];ring]
  refine avg_prod_le hx.cb hy.cb (q.poly _ _).cb (q.poly _ _).cb ?_
  intro s hs t ht
  have hp := q.earlier (k:=k+1) (u:=g+2) (v:=2) (b:=b) (l:=l) (j:=j)
    (by omega) (by omega) hs ht (by omega) (by omega) (by omega)
  linarith only [mul_le_mul_of_nonneg_left hp (mul_nonneg (sub_nonneg.mpr hs.2)
    (sub_nonneg.mpr ht.2))]
end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.mixed_credit
#print axioms Votes.Caps.Boxes.reserve_credit

