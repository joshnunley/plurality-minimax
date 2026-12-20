import VoteAverage
import Mathlib.MeasureTheory.Integral.Prod

open Finset Function
noncomputable section
namespace Votes.Caps

open MeasureTheory intervalIntegral
abbrev Plane := ℝ → ℝ → ℝ

def square (f : Plane) := avg fun s => avg (f s)

variable {f g : Plane}

theorem mean_cont (h : Continuous (uncurry f)) : Continuous (fun s => avg (f s)) :=
  continuous_parametric_intervalIntegral_of_continuous h continuous_const

theorem square_flip (h : Continuous (uncurry f)) :
    square f = square (fun s t => f t s) := by
  let I := Set.Ioc (0:ℝ) 1
  have hi : Integrable (uncurry f) ((volume.restrict I).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    have hh : IntegrableOn (uncurry f)
        (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) (volume.prod volume) :=
      ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) h.continuousOn
    exact hh.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp only [square,avg,integral_of_le zero_le_one]
  exact integral_integral_swap hi

theorem square_add (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g)) :
    square (fun s t => f s t + g s t) = square f + square g := by
  unfold square
  rw [←avg_add (mean_cont hf) (mean_cont hg)]
  exact congrArg avg (funext fun s => avg_add (hf.uncurry_left s) (hg.uncurry_left s))

theorem square_le (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g))
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, f s t ≤ g s t) :
    square f ≤ square g :=
  avg_le (mean_cont hf) (mean_cont hg) fun s hs =>
    avg_le (hf.uncurry_left s) (hg.uncurry_left s) (h s hs)

theorem square_pair (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g))
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, t ≤ s →
      f s t + f t s ≤ g s t + g t s) :
    square f ≤ square g := by
  have hf' : Continuous (uncurry (fun s t => f t s)) := hf.comp continuous_swap
  have hg' : Continuous (uncurry (fun s t => g t s)) := hg.comp continuous_swap
  have hh : square (fun s t => f s t + f t s) ≤ square (fun s t => g s t + g t s) := by
    refine square_le (f:=fun s t => f s t + f t s) (g:=fun s t => g s t + g t s)
      (hf.add hf') (hg.add hg') ?_
    intro s hs t ht
    rcases le_total t s with he|he
    · exact h s hs t ht he
    rw [add_comm,add_comm (g s t)]
    exact h t ht s hs he
  rw [square_add hf hf',square_add hg hg',←square_flip hf,←square_flip hg] at hh
  linarith only [hh]

theorem square_mul (u v : ℝ → ℝ) :
    square (fun s t => u s * v t) = avg u * avg v := by
  simp only [square,avg_left,avg_right]

theorem square_left (z : ℝ) (f : Plane) :
    square (fun s t => z*f s t) = z*square f := by
  simp only [square,avg_left]

end Votes.Caps
#print axioms Votes.Caps.square_pair

