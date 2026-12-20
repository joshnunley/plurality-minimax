import VoteGapScalar

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

open Real

theorem two_spread (hp : Profile p a b) (hl : 83 ≤ l) (hn : l ≤ n) (ht : Tied A n)
    (hb : residualMass p b + 2*p.val a = 1) : Spread p a b n l := by
  let r := residualMass p b
  let X := 161/200*√(l:ℝ)
  let K := 1+2*X*r
  have hr : 0 ≤ r := (residual_bounds hp).1
  have ha : r ≤ p.val a := residual_le hp
  have hx : 0 ≤ X := by unfold X;positivity
  have hk : 0 < K := by unfold K;positivity
  have hv : 1/4 ≤ p.val a := by change r + 2*p.val a = 1 at hb;linarith
  have hu : p.val a ≤ 1/2 := by change r + 2*p.val a = 1 at hb;linarith
  have he := gap_scale hr ha hb hl
  have h₀ : 0 < l := by omega
  have hh : 0 < √((l:ℝ)*2*p.val a) := by
    have h₁ := hp.2.1.trans_eq hp.2.2.1.symm
    positivity
  refine cap_scaled hp (P₀:=1/K) (by positivity) ?_ ?_
  · intro k
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hk]
    apply le_trans _ (live_price hp h₀)
    rw [←hp.2.2.1]
    apply le_of_mul_le_mul_right _ hh
    have hs := mul_le_mul_of_nonneg_right (gap_estimate hp hv hu hl k) hk.le
    change (1+(4*p.val a-1)^l)*(42/100)*K ≤ _ at he
    linarith only [hs,he]
  have hd : 1 ≤ ((n:ℝ)*cutoff A n/l)*X := effective_scale (by omega) ht h₀ hn
  change 2*(1/K)*r ≤ _
  apply le_of_mul_le_mul_right _ hk
  rw [mul_right_comm _ r K, mul_assoc 2,one_div,inv_mul_cancel₀ hk.ne',mul_one,
    mul_assoc _ (1-K⁻¹),sub_mul,one_mul,inv_mul_cancel₀ hk.ne']
  unfold K
  linarith only [mul_le_mul_of_nonneg_right hd hr]

/-- At and above 92 ballots only the unforced tied derivative test
is required, for the relevant ordinary sample sizes. -/
theorem cutoff_from_unforced (hn : 92 ≤ n)
    (ht : 3 ≤ Fintype.card A → ∀ (p : Dist A) (a b : A), Profile p a b → NeedTie p a b n) :
    Conclusion A n := by
  apply cutoff_from_two_regular (by omega)
  intro hm hv p a b hp
  have hf : Tied A n := need_at_n (by omega) (ht hm)
  have hd := ht hm p a b hp
  refine ⟨hd,fun _ hh l t he hl hw => ?_⟩
  obtain ⟨_,_,_,hb⟩ := hh.resolve_left (by omega)
  exact enough_from_spread hp (by omega) (by omega) (hd l t he hl hw.2.2.1)
    (two_spread hp (t_small he hn hw.2.2.1) (by omega) hf hb) t

theorem cutoff_from_tied (hn : 92 ≤ n)
    (ht : 3 ≤ Fintype.card A → ∀ l t : ℕ, n=l+t → t^2 < l → Tied A l) :
    Conclusion A n := by
  apply cutoff_from_unforced hn
  intro hm p a b hp l t he _ hw
  exact ht hm l t he hw p a b hp

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.two_spread
#print axioms Votes.Phase.Sparse.cutoff_from_unforced
#print axioms Votes.Phase.Sparse.cutoff_from_tied

