import VoteRayValue
import Mathlib.Analysis.Calculus.Deriv.Pow
open Finset Function
noncomputable section
namespace Votes
namespace Rival
variable {A : Type} [Fintype A] {n : ℕ}

open Ray Real

def poly (a b z : ℝ) := 1+a*z-b*z^2

theorem chord {b : ℝ} (hb : 0 ≤ b) (a x y t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (he : t+v=1) :
    t*poly a b x+v*poly a b y ≤ poly a b (t*x+v*y) := by
  have hs : (t*x+v*y)^2 ≤ t*x^2+v*y^2 := by
    linarith only [congrArg (fun w => w*(t*x^2+v*y^2)) he,
      mul_nonneg (mul_nonneg ht hv) (sq_nonneg (x-y))]
  unfold poly
  linarith only [he,mul_le_mul_of_nonneg_left hs hb]

variable [DecidableEq A] [Nontrivial A]

def Shape (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) (a b : ℝ) :=
  ∀ z ∈ Set.Icc (0:ℝ) 1, 1-response (P A n) z =
    (1-u A)*(1-z)^2*poly a b z

variable {a b : ℝ}

theorem shape_cut (hf : Shape A n a b) :
    cutoff A n = 1/(2-a) := by
  let g (z : ℝ) := (1-u A)*(1-z)^2*poly a b z
  have h0 := hasDerivAt_id' (0:ℝ)
  have h1 : HasDerivAt (poly a b) a 0 := by
    unfold poly
    apply (((h0.const_mul a).const_add 1).sub ((h0.fun_pow 2).const_mul b)).congr_deriv
    norm_num
  have h2 : HasDerivAt g (-((1-u A)*(2-a))) 0 := by
    apply ((((h0.const_sub 1).fun_pow 2).const_mul (1-u A)).fun_mul h1).congr_deriv
    norm_num [poly]
    ring
  have h3 : HasDerivWithinAt (fun z => 1-response (P A n) z) (-((1-u A)*(2-a)))
      (Set.Icc (0:ℝ) 1) 0 :=
    h2.hasDerivWithinAt.congr hf (hf _ ⟨le_rfl,zero_le_one⟩)
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1) 0 (Set.left_mem_Icc.mpr zero_le_one)
  have he := (h3.derivWithin hu).symm.trans
    (((response_deriv (P A n)).const_sub 1).hasDerivWithinAt.derivWithin hu)
  rw [(advantage_eq_iff _).mpr plurality_top,neg_inj] at he
  rw [cutoff,← he, ← mul_one (1-u A), mul_assoc,one_mul]
  exact mul_div_mul_left 1 (2-a) (sub_pos.mpr (u_lt_one A)).ne'

theorem shape_log (hn : 0 < n) (hf : Shape A n a b) (hb : 0 ≤ b) : LogLoss A n := by
  have hc := sub_pos.mpr (u_lt_one A)
  have hp (z : ℝ) (hz : z ∈ Set.Ico (0:ℝ) 1) : 0 < poly a b z := by
    have ht := fail_pos (A:=A) hn hz.1 hz.2
    rw [hf z ⟨hz.1,hz.2.le⟩] at ht
    exact pos_of_mul_pos_right ht (by positivity)
  have hl (z : ℝ) (hz : z ∈ Set.Ico (0:ℝ) 1) :
      log (1-response (P A n) z) =
      log (1-u A)+2*log (1-z)+log (poly a b z) := by
    have hz' := sub_pos.mpr hz.2
    rw [hf z ⟨hz.1,hz.2.le⟩, log_mul (by positivity) (hp z hz).ne',
      log_mul hc.ne' (by positivity),log_pow]
    norm_num
  refine ⟨convex_Ico _ _,?_⟩
  intro x hx y hy t v ht hv he
  have hz := (convex_Ico (0:ℝ) 1) hx hy ht hv he
  have hw := strictConcaveOn_log_Ioi.concaveOn.2 (hp x hx) (hp y hy) ht hv he
  have hr := strictConcaveOn_log_Ioi.concaveOn.2 (sub_pos.mpr hx.2)
    (sub_pos.mpr hy.2) ht hv he
  have hm := strictConcaveOn_log_Ioi.concaveOn.1 (hp x hx) (hp y hy) ht hv he
  dsimp only
  rw [hl x hx,hl y hy,hl _ hz]
  simp only [smul_eq_mul,Set.mem_Ioi] at hm hr hw ⊢
  rw [show t*(1-x)+v*(1-y) = 1-(t*x+v*y) by linarith only [he]] at hr
  have hq := hw.trans (Real.log_le_log hm (chord hb a x y t v ht hv he))
  linarith only [hr,hq,congrArg (fun w => w*log (1-u A)) he]

end Rival
end Votes
#print axioms Votes.Rival.shape_cut
#print axioms Votes.Rival.shape_log
