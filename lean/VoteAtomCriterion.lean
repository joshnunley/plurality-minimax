import VoteAtomControl

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem cutoff_from_spread (hn : 9 ≤ n)
    (ht : 3 ≤ Fintype.card A → 9 ≤ n → ∀ (p : Dist A) (a b : A), Profile p a b →
      NeedTie p a b n ∧
      (¬ Budget p b n → ∀ l t, n = l+t → 5 ≤ l → Window p b n l t → Spread p a b n l)) :
    Conclusion A n := by
  apply cutoff_from_ties (by omega)
  intro hm hv p a b hp
  obtain ⟨hs,h⟩ := ht hm hv p a b hp
  refine ⟨hs,fun hb l t he hl hw => ?_⟩
  exact enough_from_spread hp (by omega) (by omega) (hs l t he hl hw.2.2.1)
    (h hb l t he hl hw) t

theorem cap_scaled {P₀ : ℝ} (hp : Profile p a b)
    (h : 0 < P₀) (hc : MarginCap p a b l (P₀ * chance p a l 0 b))
    (he : 2*P₀*residualMass p b ≤ ((n:ℝ)*cutoff A n/l)*(1-P₀)) :
    Spread p a b n l := by
  refine ⟨_,mul_pos h (chance_start hp l),hc,?_⟩
  linarith only [mul_le_mul_of_nonneg_right he (chance_start hp l).le]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.cutoff_from_spread
#print axioms Votes.Phase.Sparse.cap_scaled

