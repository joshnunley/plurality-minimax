import VoteAtomThreeScale

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

open Real

theorem three_binomial (hp : Profile p a b) (hl : 83 ≤ l) (hn : l ≤ n) (ht : Tied A n)
    (hb : residualMass p b + 3*p.val a = 1) : BinCheck p a b n l := by
  let r := residualMass p b
  let v := p.val a
  have hr : 0 ≤ r := (residual_bounds hp).1
  have hn₄₁ : 41 ≤ n := by omega
  obtain ⟨h₀,h₁⟩ := three_scale hr (residual_le hp) hb hl
  let D := (n:ℝ)*cutoff A n/l
  let H := √(varianceB l v)
  have hH : 0 < H := Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) h₀)
  have hn' : 0 < n := by omega
  have hl' : 0 < l := by omega
  have hd : 0 < D := div_pos (mul_pos (Nat.cast_pos.mpr hn') (cutoff_pos hn'))
    (Nat.cast_pos.mpr hl')
  have h₂ : 1 ≤ D*(161/200*√(l:ℝ)) := effective_scale hn₄₁ ht hl' hn
  have h₃ : (D+2*r)*(42/100) ≤ D*(1-r-v)*H := by
    change (42/100)*(1+2*(161/200*√(l:ℝ))*r) ≤ (1-r-v)*H at h₁
    linarith only [mul_le_mul_of_nonneg_left h₁ hd.le,mul_le_mul_of_nonneg_right h₂ hr]
  intro j _
  change (D+2*r)*bernoulliAtom l v j ≤ D*(1-r-v)
  apply le_of_mul_le_mul_right _ hH
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (binomial_tenth l j h₀)
    (by positivity : 0 ≤ D+2*r)).trans h₃


theorem t_small (he : n=l+t) (hn : 92 ≤ n) (hw : t^2 < l) : 83 ≤ l := by
  by_contra! h
  have ht : t < 10 := by
    by_contra! hh
    have hf := Nat.pow_le_pow_left hh 2
    omega
  omega

theorem cutoff_from_two_regular (hn : 9 ≤ n)
    (ht : 3 ≤ Fintype.card A → 9 ≤ n → ∀ (p : Dist A) (a b : A), Profile p a b →
      NeedTie p a b n ∧
      (¬ Budget p b n → (n ≤ 91 ∨ ((regulars p b).card = 2 ∧
        0 < residualMass p b ∧ residualMass p b < p.val a ∧
        residualMass p b + 2*p.val a = 1)) → Exception p a b n)) : Conclusion A n := by
  apply cutoff_from_three (by omega)
  intro hm hv p a b hp
  have hf : Tied A n := need_at_n (by omega) (fun p a b h => (ht hm hv p a b h).1)
  obtain ⟨hd,hc⟩ := ht hm hv p a b hp
  refine ⟨hd,fun hb cond l t he hl hw => ?_⟩
  by_cases hh : n ≤ 91
  · exact hc hb (Or.inl hh) l t he hl hw
  obtain ⟨hr,hu,hs|hs⟩ := cond.resolve_left hh
  · exact hc hb (Or.inr ⟨hs.1,hr,hu,hs.2⟩) l t he hl hw
  have hl' := t_small he (by omega) hw.2.2.1
  exact enough_from_spread hp (by omega) (by omega) (hd l t he hl hw.2.2.1)
    (bin_spread hp (by omega) (by omega) (three_binomial hp hl' (by omega) hf hs.2)) t

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.three_binomial
#print axioms Votes.Phase.Sparse.cutoff_from_two_regular

