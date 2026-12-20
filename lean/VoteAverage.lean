import VoteCaps
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Finset Function
noncomputable section
namespace Votes.Caps

open intervalIntegral

def avg (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f x

theorem avg_nn {f : ℝ → ℝ} (h : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x) :
    0 ≤ avg f := integral_nonneg zero_le_one h

theorem avg_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ g x) : avg f ≤ avg g :=
  integral_mono_on zero_le_one (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x + g x) = avg f + avg g :=
  integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem avg_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun x => f x - g x) = avg f - avg g :=
  integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem avg_left (a : ℝ) (f : ℝ → ℝ) : avg (fun t => a * f t) = a * avg f :=
  integral_const_mul a f

theorem avg_right (a : ℝ) (f : ℝ → ℝ) : avg (fun t => f t * a) = avg f * a :=
  integral_mul_const a f

theorem avg_sum {A : Type} (S : Finset A) (f : A → ℝ → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    avg (fun t => ∑ i ∈ S, f i t) = ∑ i ∈ S, avg (f i) :=
  integral_finsetSum fun i hi => (hf i hi).intervalIntegrable _ _

theorem avg_power (n : ℕ) : avg (fun t => t^n) = ((n:ℝ)+1)⁻¹ := by
  simp [avg,integral_pow]

theorem avg_linear {f g h j : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hj : Continuous j)
    {a b c d : ℝ} (hle : ∀ t ∈ Set.Icc (0:ℝ) 1, a*f t + b*g t ≤ c*h t + d*j t) :
    a*avg f + b*avg g ≤ c*avg h + d*avg j := by
  have ha : Continuous (fun t => a*f t) := continuous_const.mul hf
  have hb : Continuous (fun t => b*g t) := continuous_const.mul hg
  have hc : Continuous (fun t => c*h t) := continuous_const.mul hh
  have hd : Continuous (fun t => d*j t) := continuous_const.mul hj
  have hx := avg_le (ha.add hb) (hc.add hd) hle
  change avg (fun t => a*f t+b*g t) ≤ avg (fun t => c*h t+d*j t) at hx
  rwa [avg_add ha hb,avg_add hc hd,avg_left,avg_left,avg_left,avg_left] at hx

theorem avg_pair {f g h j : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hj : Continuous j)
    (hle : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, s ≤ t →
      f s*g t + g s*f t ≤ h s*j t + j s*h t) :
    avg f * avg g ≤ avg h * avg j := by
  have hv (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      avg g*f s + avg f*g s ≤ avg j*h s + avg h*j s := by
    rw [mul_comm (avg g),mul_comm (avg f),mul_comm (avg j),mul_comm (avg h)]
    refine avg_linear hg hf hj hh (fun t ht => ?_)
    rcases le_total s t with h|h
    · exact hle s hs t ht h
    linarith only [hle t ht s hs h]
  linarith only [avg_linear hf hg hh hj hv]

end Votes.Caps
#print axioms Votes.Caps.avg_pair

