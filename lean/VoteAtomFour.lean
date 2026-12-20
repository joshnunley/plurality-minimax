import VoteAtomFourScale

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

open Real

omit [Nontrivial A] in
theorem regular_mass (hp : Profile p a b) :
    residualMass p b + (regulars p b).card * p.val a = 1 := by
  have hh : (((regulars p b).erase a).card:ℝ) + 1 = (regulars p b).card := by
    exact_mod_cast card_erase_add_one (s:=regulars p b)
      (show a ∈ regulars p b from mem_filter.mpr ⟨mem_univ _,hp.2.2.1⟩)
  have he := live_mass hp
  rw [←hh,hp.2.2.1]
  linarith only [he,hp.2.2.1]

theorem four_binomial (hp : Profile p a b) (hl : 83 ≤ l) (hn : l ≤ n)
    (hs : 4 ≤ (regulars p b).card) : BinCheck p a b n l := by
  rcases le_total (p.val a) (1/9) with h|h
  · exact wide_binomial hp (by omega) hn h
  let r := residualMass p b
  let v := p.val a
  have hr : 0 ≤ r := (residual_bounds hp).1
  have hv : 0 ≤ v := p.nn _
  have hs' : (4:ℝ) ≤ (regulars p b).card := by exact_mod_cast hs
  have hb : r+4*v ≤ 1 :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs' hv)).trans_eq (regular_mass hp)
  obtain ⟨h₀,h₁⟩ := four_scale h hr (residual_le hp) hb hl
  let D := (n:ℝ)*cutoff A n/l
  let H := √(varianceB l v)
  have hH : 0 < H := Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) h₀)
  have hn' : 0 < n := by omega
  have hl' : 0 < l := by omega
  have hd : 0 < D := div_pos (mul_pos (Nat.cast_pos.mpr hn') (cutoff_pos hn'))
    (Nat.cast_pos.mpr hl')
  have h₂ : 1 ≤ D*√(l:ℝ) := sample_scale A hl' hn
  have h₃ : (D+2*r)*(47/100) ≤ D*(1-r-v)*H := by
    change (47/100)*(1+2*√(l:ℝ)*r) ≤ (1-r-v)*H at h₁
    linarith only [mul_le_mul_of_nonneg_left h₁ hd.le,mul_le_mul_of_nonneg_right h₂ hr]
  intro j _
  change (D+2*r)*bernoulliAtom l v j ≤ D*(1-r-v)
  apply le_of_mul_le_mul_right _ hH
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (binomial_sharp l j h₀)
    (by positivity : 0 ≤ D+2*r)).trans h₃

theorem four_paid (hp : Profile p a b) (he : n=l+t) (hw : Window p b n l t)
    (hd : 1 ≤ cutoff A l * change (P A l) p (move b a) b)
    (hn : 92 ≤ n) (hs : 4 ≤ (regulars p b).card) : Enough p a b n l t := by
  have hl : 83 ≤ l := by
    by_contra! h
    have ht := hw.2.2.1
    have hu : t < 10 := by
      by_contra! hh
      have hf := Nat.pow_le_pow_left hh 2
      omega
    omega
  exact enough_from_spread hp (by omega) (by omega) hd
    (bin_spread hp (by omega) (by omega) (four_binomial hp hl (by omega) hs)) t

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.regular_mass
#print axioms Votes.Phase.Sparse.four_binomial
#print axioms Votes.Phase.Sparse.four_paid

