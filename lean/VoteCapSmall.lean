import VoteCapUpper

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem small_tail_arithmetic {M N L D P F Y R : ℝ}
    (hm : 1 ≤ M) (hn : 0 < N) (hd : 0 < D) (hp : 0 ≤ P) (hr : 0 ≤ R)
    (ht : M*L ≤ (M-1)*N) (hu : M*D ≤ (M-1)*N) (hs : M*P ≤ 1)
    (hc : 2*(F+R) ≤ (M-1)*P)
    (hb : (M-1)*N*P - N*(M-1)/M*F - L*(M*(M-1)/2)*P^2 ≤ D*Y) :
    R ≤ Y - P := by
  have hm' : 0 < M := by linarith
  have hk : 0 ≤ M-1 := sub_nonneg.mpr hm
  have hv := mul_le_mul_of_nonneg_right ht (mul_nonneg
    (mul_nonneg hk hm'.le) (sq_nonneg P))
  have hw := mul_le_mul_of_nonneg_left hs (mul_nonneg
    (mul_nonneg (sq_nonneg (M-1)) hn.le) hp)
  have hx := mul_le_mul_of_nonneg_left hc (mul_nonneg hk hn.le)
  have hy := mul_le_mul_of_nonneg_right hu (add_nonneg hp hr)
  have hz := mul_le_mul_of_nonneg_left hb hm'.le
  have hf := div_mul_cancel₀ (N*(M-1)) hm'.ne'
  apply le_of_mul_le_mul_left _ (mul_pos hm' hd)
  linarith only [hv,hw,hx,hy,hz,congrArg (fun t : ℝ => t*F) hf]

theorem mean_lower (hn : 0 < n) :
    size A*((n:ℝ)-maxMean (uniform A) n) ≤ (size A-1)*n := by
  have h := slope_pos (A:=A) hn
  change 0 < maxMean (uniform A) n - (n:ℝ)*u A at h
  have hh := mul_pos (size_pos A) h
  rw [mul_sub,mul_left_comm (size A) (n:ℝ),size_u,mul_one] at hh
  linarith only [hh]

theorem small_tail (e : A) [Nontrivial (others e)] (hn : 2 ≤ n) {h : ℕ}
    (hh : h < n) (hl : n < Fintype.card A*h) (hs : size A * countTail e n h ≤ 1)
    (hr : 0 ≤ r) (hc : 2*(countAtom e (n-1) h+r) ≤ (size A-1)*countTail e n h) :
    r ≤ peakTail A n h - countTail e n h := by
  have hm : 1 ≤ size A := by
    unfold size;exact_mod_cast (Fintype.card_pos_iff.mpr ⟨e⟩)
  have ht : (n:ℝ) ≤ size A * ↑(h+1) := by
    unfold size
    exact_mod_cast (show n ≤ Fintype.card A * (h+1) by rw [Nat.mul_add];omega)
  exact small_tail_arithmetic hm (Nat.cast_pos.mpr (by omega : 0 < n))
    (coincident_count e hn) (count_tail_unit e n h).1 hr
    (L:=(n:ℝ)-↑(h+1)) (by linarith only [ht]) (mean_lower (by omega)) hs hc (quadratic_peak_tail e hn hh)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.small_tail_arithmetic
#print axioms Votes.Phase.Sparse.small_tail

