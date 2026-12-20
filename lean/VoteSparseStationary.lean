import VoteSparseDerivative

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

omit [Nontrivial A] in
theorem admissible (hp : 0 < p.val j) (k : A) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ q : Dist A, q.val = shift p (move k j) t := by
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [ht,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)] with t h₁ h₂
  have h : ∀ i, 0 ≤ shift p (move k j) t i := by
    intro i
    have hi := p.nn i
    have hl := mul_nonneg h₁.le ((pure k).nn i)
    rw [shift,move,mul_sub]
    by_cases he : j = i
    · subst i; rw [show (pure j).val j = 1 by simp [pure],mul_one]
      linarith
    rw [show (pure j).val i = 0 by simp [pure,he],mul_zero]
    linarith
  have he : ∑ i, shift p (move k j) t i = 1 := by
    simp only [shift,move,sum_add_distrib,←mul_sum,sum_sub_distrib,Dist.total,sub_self,
      mul_zero,add_zero]
  exact ⟨⟨_,h,he⟩,rfl⟩

omit [Nontrivial A] in
theorem stationary_side {R : Rule A n} (hw : Worst R d p a)
    (haj : a ≠ j) (hak : a ≠ k) (hp : 0 < p.val j) :
    law R p.val j - law R p.val k +
      ((∑ i, p.val i * change R p (move j k) i) + d * change R p (move j k) a) ≤ 0 := by
  let v := move k j
  have hg : HasDerivAt (fun t => risk R (shift p v t) d a)
      (marginD R p a v - d * change R p v a) 0 := by
    have hx := (margin_deriv R p a v).fun_add
      (((law_deriv R p v a).const_sub 1).const_mul d)
    simpa only [risk,zero_mul,add_zero,mul_neg,sub_eq_add_neg] using! hx
  have hz : marginD R p a v - d * change R p v a ≤ 0 := by
    by_contra! h
    obtain ⟨t,ht,q,hq⟩ := ((increase hg h).and (admissible hp k)).exists
    rw [shift_zero] at ht
    exact ht.not_ge (hq ▸ hw q a)
  have hv : v a = 0 := by simp [v,move,pure,haj.symm,hak.symm]
  rw [marginD,hv] at hz
  unfold v at hz
  rw [move_payoff] at hz
  simp only [reverse_change R p k j,mul_neg,sum_neg_distrib] at hz
  linarith only [hz]

theorem flatten (hn : 2 ≤ n) (ha : Leads p a) (hd : 0 ≤ d) (hu : d ≤ 1)
    (hw : Worst (P A n) d p a) (hs : (n:ℝ)^2 * p.val a ≤ 1/4)
    (haj : a ≠ j) (hak : a ≠ k) : p.val j ≤ p.val k := by
  by_contra! hp
  have hx := stationary_side hw haj hak ((p.nn k).trans_lt hp)
  have hq := sub_nonneg.mpr (win_mono (n:=n) p hp.le)
  have h₀ : 0 < (p.val j-p.val k) * (1-3*(n:ℝ)^2*p.val a-(n:ℝ)^4*p.val a^2) := by
    have h₁ := mul_self_le_mul_self (mul_nonneg (sq_nonneg _) (p.nn a)) hs
    exact mul_pos (sub_pos.mpr hp) (by linarith only [hs,h₁])
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1+1 := ⟨n-2,by omega⟩
  have hb := derivative_bound ha haj hak hd hu hp m
  rw [show (↑(m+1+1):ℝ) = (m:ℝ)+2 by push_cast;ring] at h₀
  exact hx.not_gt (add_pos_of_nonneg_of_pos hq (h₀.trans_le hb))

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.flatten

