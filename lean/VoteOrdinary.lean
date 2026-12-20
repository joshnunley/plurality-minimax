import VoteGaps

open Finset Function
noncomputable section
namespace Votes.Caps

variable {X Y : Grid} {k l g w : ℕ}
theorem diff_nn (h : l ≤ k) (hgw : w ≤ g) (hn : 0 ≤ X k g * Y l w)
    (hv : X k w * Y l g ≤ X k g * Y l w) : 0 ≤ diff X Y k l g w := by
  have hf := fall_ratio h hgw
  rw [mul_comm (fall l g),mul_comm (fall l w)] at hf
  unfold diff
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hv (mul_nonneg (fall_nn _ _) (fall_nn _ _))).trans
    (mul_le_mul_of_nonneg_right hf hn))

namespace Boxes
variable {A : Type} (q : Boxes A) {e f : ℕ} {z u : Fn}

theorem shift_compare (h : l < k) (hgw : w < g) (he : e ≤ 1)
    (hz : Continuous z) (hu : Continuous u) (hz' : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ z t)
    (hu' : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ u t) (f : ℕ) :
    avg (fun t => z t * q.F k (w+e) t) * avg (fun t => u t * q.F l (g+f) t) ≤
    avg (fun t => z t * q.F k (g+e) t) * avg (fun t => u t * q.F l (w+f) t) := by
  apply avg_prod_le (hz.mul (q.poly _ _).cont) (hu.mul (q.poly _ _).cont)
    (hz.mul (q.poly _ _).cont) (hu.mul (q.poly _ _).cont)
  intro s hs t ht
  simp only [Pi.mul_apply]
  have ht' := q.trade (i:=w+e) (j:=g+f) (u:=g+e) (v:=w+f) h hs ht
    (by omega) (by omega) (by omega)
  linarith only [mul_le_mul_of_nonneg_left ht' (mul_nonneg (hz' s hs) (hu' t ht))]

theorem same_zero (h : l < k) (g e : ℕ)
    (hz : Continuous z) (hz' : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ z t) :
    avg (fun t => t*(z t * q.F k e t)) * avg (fun t => z t * q.F l (g+e) t) ≤
    avg (fun t => z t * q.F k (g+e) t) * avg (fun t => t*(z t * q.F l e t)) := by
  apply avg_pair (continuous_id.mul (hz.mul (q.poly _ _).cont)) (hz.mul (q.poly _ _).cont)
    (hz.mul (q.poly _ _).cont) (continuous_id.mul (hz.mul (q.poly _ _).cont))
  intro s hs t ht hst
  simp only [Pi.mul_apply,id_eq]
  have h₁ := q.trade (i:=e) (j:=g+e) (u:=g+e) (v:=e) h hs ht (by omega) (by omega) (by omega)
  have h₂ := q.trade (i:=e) (j:=g+e) (u:=g+e) (v:=e) h ht hs (by omega) (by omega) (by omega)
  have h₃ := q.reflect (i:=e) (j:=g+e) h.le ht hs hst (by omega)
  have h₀ := mul_nonneg (hz' s hs) (hz' t ht)
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg h₀ ht.1),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg h₀ hs.1),
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg h₀ (sub_nonneg.mpr hst))]

end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.same_zero

