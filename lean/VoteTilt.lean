import VoteScan
import VoteReversal

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} {p : A → ℝ} {k l n : ℕ} {s t x y : ℝ}

def scoreRow (p : A → ℝ) (S : List A) (n : ℕ) (y : ℝ) (k : ℕ) (t : ℝ) :=
  y^k * ff k * (tieRow p S k (residual n k) t +
    (y⁻¹ * k) * joinRow p S k (residual n k+1) t)

def scoreC (p : A → ℝ) (S : List A) (n : ℕ) (y : ℝ) (k : ℕ) :=
  avg (scoreRow p S n y k)

theorem score_cont (p : A → ℝ) (S : List A) (n : ℕ) (y : ℝ) (k : ℕ) :
    Continuous (scoreRow p S n y k) :=
  continuous_const.mul ((tie_cont _ _ _ _).add (continuous_const.mul (join_cont _ _ _ _)))

theorem scoreC_eq (p : A → ℝ) (S : List A) (n : ℕ) (y : ℝ) (k : ℕ) :
    scoreC p S n y k = y^k * (C p S n k + y⁻¹ * D p S n k) := by
  have hc : Continuous (fun t => y⁻¹ * k * joinRow p S k (residual n k+1) t) :=
    continuous_const.mul (join_cont _ _ _ _)
  unfold scoreC scoreRow
  rw [avg_left,avg_add (tie_cont _ _ _ _) hc,avg_left,C,D]
  ring

theorem event_score (p : A → ℝ) (S : List A) (n : ℕ) (x : ℝ) (hy : 0 < y) :
    event p S n x y = ∑ k ∈ range (n+1), x^k * scoreC p S n y k := by
  have hx : x * J p S n (x*y) = y⁻¹ * (x*y*J p S n (x*y)) := by field_simp
  rw [event,hx,J_mul,H,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [scoreC_eq,mul_pow]
  ring

def common (k : ℕ) (x y : ℝ) := x^k * y^k * ff k / (k.factorial:ℝ)

theorem common_nn (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) : 0 ≤ common k x y :=
  div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hx k) (pow_nonneg hy k)) (ff_pos k).le)
    (Nat.cast_nonneg _)

theorem common_flip (k : ℕ) (x y : ℝ) : common k x y = common k y x := by
  unfold common;rw [mul_comm (x^k)]

theorem score_combo (p : A → ℝ) (S : List A) (n : ℕ) {j : A}
    (hj : 0 < p j) (k : ℕ) (t y : ℝ) :
    scoreRow p (j::S) n y k t =
    common k y (p j) * combo k t (residuals p S n k t) y⁻¹ (p j)⁻¹ := by
  have hq := ways_scan p S n k hj t 0
  rw [add_zero] at hq
  rw [scoreRow,tieRow,joinRow,hq,ways_scan p S n k hj t 1,atom_nat,common,combo]
  ring

theorem avg_prod_le {f g h j : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hj : Continuous j)
    (hle : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, f s*g t ≤ h s*j t) :
    avg f * avg g ≤ avg h * avg j := by
  refine avg_pair hf hg hh hj (fun s hs t ht _ => ?_)
  linarith only [hle s hs t ht,hle t ht s hs]

theorem score_order (hp : ∀ a, 0 ≤ p a) (S : List A) (n : ℕ)
    {a j : A} (hj : 0 < p j) (ha : p j ≤ p a) (hkl : k < l) :
    scoreC p (a::S) n (p j) l * scoreC p (j::S) n (p a) k ≤
    scoreC p (j::S) n (p a) l * scoreC p (a::S) n (p j) k := by
  unfold scoreC
  apply avg_prod_le (score_cont ..) (score_cont ..) (score_cont ..) (score_cont ..)
  intro s hs t ht
  have h := combo_order hp S n hkl hs ht (inv_nonneg.mpr (hp a)) (inv_anti₀ hj ha)
  rw [score_combo p S n (hj.trans_le ha),score_combo p S n hj,score_combo p S n hj,
    score_combo p S n (hj.trans_le ha),common_flip k (p j),common_flip l (p j)]
  linarith only [mul_le_mul_of_nonneg_left h
    (mul_nonneg (common_nn (hp a) (hp j) l) (common_nn (hp a) (hp j) k))]

end Votes.Caps
#print axioms Votes.Caps.score_order

