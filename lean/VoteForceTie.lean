import VoteForceMix

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

def Profile (p : Dist A) (a b : A) :=
  a ≠ b ∧ 0 < p.val b ∧ p.val a = p.val b ∧ (∀ j, p.val j ≤ p.val b) ∧
    (Pack.thin p b).card ≤ 1

def TiedTest (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ (p : Dist A) (a b : A), Profile p a b → Check p a b n

omit [Nontrivial A] in
theorem to_tie {q : Dist A} (hb : 0 < q.val b) (hab : q.val b < q.val a)
    (hl : Pack.second q a b) (hc : (Pack.thin q b).card ≤ 1) :
    ∃ (p : Dist A) (r : ℝ), Profile p a b ∧ 0 < r ∧ r ≤ 1 ∧ q.val = mix a r p.val := by
  let r := 1 - (q.val a - q.val b)
  have hr : 0 < r := by unfold r; linarith [dist_le_one q a]
  have hu : r ≤ 1 := sub_le_self _ (sub_nonneg.mpr hab.le)
  have hne : a ≠ b := fun he => hab.ne (congrArg q.val he.symm)
  let z := fun j => q.val j - (1-r) * (pure a).val j
  have hza : z a = q.val b := by simp [z,r,pure]
  have hzo (j : A) (hj : j ≠ a) : z j = q.val j := by simp [z,pure,hj.symm]
  let p : Dist A := {
    val := fun j => z j / r
    nn := fun j => div_nonneg (by
      by_cases h : j = a
      · rw [h,hza];exact hb.le
      rw [hzo j h];exact q.nn _) hr.le
    total := by
      unfold z
      rw [←sum_div,sum_sub_distrib,←mul_sum,Dist.total,Dist.total,mul_one,sub_sub_cancel,
        div_self hr.ne'] }
  have hpa : p.val a = p.val b := by change z a / r = z b / r; rw [hza,hzo b hne.symm]
  have hpb : p.val b = q.val b / r := congrArg (· / r) (hzo b hne.symm)
  refine ⟨p,r,⟨hne,by rw [hpb];exact div_pos hb hr,hpa,?_,?_⟩,hr,hu,?_⟩
  · intro j
    by_cases h : j = a
    · rw [h,hpa]
    rw [hpb]
    change z j/r ≤ _
    rw [hzo j h]
    exact div_le_div_of_nonneg_right (hl j h) hr.le
  · apply le_trans (card_le_card ?_) hc
    intro j hj
    obtain ⟨h₁,h₂⟩ := Pack.thin_iff.mp hj
    have h : j ≠ a := fun e => h₂.ne ((congrArg p.val e).trans hpa)
    rw [hpb] at h₂
    change z j/r < _ at h₂
    change 0 < z j/r at h₁
    rw [hzo j h,div_lt_div_iff_of_pos_right hr] at h₂
    rw [hzo j h,lt_div_iff₀ hr,zero_mul] at h₁
    exact Pack.thin_iff.mpr ⟨h₁,h₂⟩
  funext j
  change q.val j = r * (z j/r) + _
  rw [mul_div_cancel₀ _ hr.ne']
  exact (sub_add_cancel _ _).symm

theorem packed_test (hn : 0 < n) (ht : TiedTest A n) : Pack.Test A n := by
  intro q a b hb hab hl hc
  obtain ⟨p,r,hp,hr,hu,hq⟩ := to_tie hb hab hl hc
  exact mix_test hn hp.2.1 hp.2.2.1 hq hr hu (ht p a b hp) hb hab

theorem from_tied (hn : 0 < n)
    (ht : 3 ≤ Fintype.card A → 5 ≤ n → TiedTest A n) : Conclusion A n :=
  Pack.cutoff_from_packed hn (fun hm hk => packed_test hn (ht hm hk))

end Votes.Phase.Force
#print axioms Votes.Phase.Force.from_tied

