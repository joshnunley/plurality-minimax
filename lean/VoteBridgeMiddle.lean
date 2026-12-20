import VoteBridgeTail

open Finset Function
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll Votes.Caps Force
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}

theorem endpoint_bound {a b t w y : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hl : a ≤ t) (hu : t ≤ b)
    (h₁ : a^m ≤ w*(a-y)) (h₂ : b^m ≤ w*(b-y)) : t^m ≤ w*(t-y) := by
  have hc (k : ℕ) : (b-a)*t^k ≤ (b-t)*a^k + (t-a)*b^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ]
      have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
        (sub_nonneg.mpr (pow_le_pow_left₀ ha hab.le k))
      linarith only [hh,mul_le_mul_of_nonneg_right ih (ha.trans hl)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith only [hc m,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hl)]

theorem middle_tail (e : A) [Nontrivial (others e)] {h : ℕ}
    (hn : 101 ≤ n) (hm : 3 ≤ Fintype.card A)
    (hl : n < Fintype.card A*h) (hh : 2*h < n)
    (hp : 1 ≤ size A * countTail e n h) (hc : EndpointChecks (Fintype.card A)) :
    TailTests e n h (alphaSmall (Fintype.card A)) := by
  obtain ⟨y,hy,hb,h₁,h₂⟩ := hc
  have h₃ : 3 ≤ size A := by unfold size;exact_mod_cast hm
  have hu : 1 / size A ≤ countTail e n h := by
    rw [div_le_iff₀ (size_pos A),mul_comm];exact hp
  have hw : 1/2 < 1-1/size A := by
    have : 1/size A < 1/2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith
  have ht := count_median e (by omega : h < n) hl.le
  have hj : 0 < endpointScale (Fintype.card A) :=
    mul_pos (by norm_num) (lt_trans (by norm_num) hw)
  have hc' := endpoint_bound (by norm_num) hw
    (show 1/2 ≤ 1-countTail e n h by linarith) (by linarith) h₁ h₂
  refine ample_test e (by omega) (x:=endpointScale (Fintype.card A)) ?_ ?_ hc'
    (atom_bound_from_100 e (by omega : 100 ≤ n-1) hy hb h)
  · have ht' := tangent_slope A n 10
    change 2*10*(maxMean (uniform A) n-n*u A) ≤ _ at ht'
    have hv : 101 ≤ (n:ℝ) := by exact_mod_cast hn
    change 9/10*(1-1/size A)*n ≤ _
    rw [one_div,←u]
    linarith only [ht',mul_nonneg (show 0 ≤ (n:ℝ)-100 by linarith)
      (sub_nonneg.mpr (u_lt_one A).le)]
  exact nonneg_of_mul_nonneg_right
    (le_trans (pow_nonneg (by linarith) _) hc') hj

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.endpoint_bound
#print axioms Votes.Phase.Sparse.middle_tail
