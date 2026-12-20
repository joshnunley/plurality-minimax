import VoteLinearCharge

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem mix_balance (p : Dist A) (a b : A) (n : ℕ) (r : ℝ) :
    1-law (P A n) (mix a r p.val) a + law (P A n) (mix a r p.val) b =
      ∑ s : Fin n → Bool, coeff r s * balance p a b s := by
  rw [mix_law,mix_law,←coeff_sum n r,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  unfold balance
  ring

theorem charged_average {w : ℝ} (hn : 0 < n) (hp : Profile p a b)
    (hq : q.val = mix a r p.val) (hr : 0 < r) (hu : r ≤ 1)
    (hw : 0 ≤ w) (hy : 0 ≤ y) (hc : Charged p a b n w y) :
    (w*r-y*(1-r))*(1-law (P A n) q.val a + law (P A n) q.val b) ≤
      cutoff A n * r * change (P A n) q (move b a) b := by
  let G := 1-law (P A n) q.val a + law (P A n) q.val b
  have hgg : G = ∑ s : Fin n → Bool, coeff r s * balance p a b s := by
    unfold G
    rw [hq,mix_balance]
  have hv := covariance hn hp hq hr hu
  have hh : p.val b * ((w+y)*((n:ℝ)*r*G) - y*n*G) ≤
      n*cutoff A n*(r*p.val b*change (P A n) q (move b a) b) := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (mul_le_mul_of_nonneg_left hv (add_nonneg hw hy)) le_rfl) hp.2.1.le)
    rw [hgg,mix_change hp.2.1 hp.2.2.1 hq,mul_sum,mul_sum,←sum_sub_distrib,mul_sum,mul_sum]
    refine sum_le_sum fun s _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (hc s) (coeff_nn hr.le hu s)]
  apply le_of_mul_le_mul_left _ (mul_pos (Nat.cast_pos.mpr hn : (0:ℝ)<n) hp.2.1)
  change _ * ((w*r-y*(1-r))*G) ≤ _
  linarith only [hh]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.charged_average

