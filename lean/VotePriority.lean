import VoteMixture

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} {p : A → ℝ} {k l : ℕ} {x y : ℤ}

theorem unweighted_step (hp : ∀ a, 0 ≤ p a) (S : List A) (hkl : k < l)
    (hxy : y ≤ x) {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ways p S k s (x+1) * ways p S l t y ≤ ways p S k s x * ways p S l t (y+1) :=
  (ways_le hp hs ht (show Before k s l t from Or.inl hkl) S).balance
    (ways_good hp hs S k) (ways_good hp ht S l) hxy (by omega) (by omega)

theorem ordered_step (hp : ∀ a, 0 ≤ p a) (S : List A) (hkl : k < l)
    (hxy : y ≤ x) {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hst : s ≤ t) :
    ways p S k s (x+1) * ways p S l t y ≤ ways p S k t x * ways p S l s (y+1) := by
  have h := ways_jump hp hs ht (show Jump s 0 t from Or.inl ⟨rfl,hst⟩) hkl.le
    (show y ≤ x+1 by omega) S
  exact h.trans (unweighted_step hp S hkl hxy ht hs)

/-- Pair priority parameters before averaging. The larger weight t(1-s)
is split into s(1-t) and t-s. The second part uses a cap comparison
at fixed total followed by a transfer of one residual ballot. -/
theorem forward_mix (hp : ∀ a, 0 ≤ p a) (S : List A) (hkl : k < l) (hxy : y ≤ x) :
    avg (joinRow p S k (x+1)) * avg (tieRow p S l y) ≤
    avg (joinRow p S l (y+1)) * avg (tieRow p S k x) := by
  apply avg_pair (join_cont _ _ _ _) (tie_cont _ _ _ _) (join_cont _ _ _ _) (tie_cont _ _ _ _)
  intro s hs t ht hst
  have h₀ := mul_nonneg hs.1 (sub_nonneg.mpr ht.2)
  unfold joinRow tieRow
  linarith only [mul_le_mul_of_nonneg_left (unweighted_step hp S hkl hxy hs ht) h₀,
    mul_le_mul_of_nonneg_left (unweighted_step hp S hkl hxy ht hs) h₀,
    mul_le_mul_of_nonneg_left (ordered_step hp S hkl hxy hs ht hst) (sub_nonneg.mpr hst)]

end Votes.Caps
#print axioms Votes.Caps.forward_mix

