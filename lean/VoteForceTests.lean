import VoteForceFlat

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

omit [DecidableEq A] [Nontrivial A] in
theorem flat_empty (hp : Profile p a b) (h : Pack.thin p b = ∅) : Flat p a := by
  intro j hj
  rw [hp.2.2.1]
  apply (hp.2.2.2.1 j).eq_or_lt.resolve_right
  intro he
  have hmem : j ∈ Pack.thin p b := Pack.thin_iff.mpr ⟨hj,he⟩
  simp [h] at hmem

def Shares (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ (p : Dist A) (a b : A), Profile p a b → Flat p a → Field p a n

def Last (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ (p : Dist A) (a b : A), Profile p a b → (Pack.thin p b).card = 1 → Check p a b n

theorem assemble_tie (hn : 0 < n) (hf : Shares A n) (hz : Last A n) : TiedTest A n := by
  intro p a b hp
  by_cases h : Pack.thin p b = ∅
  · have he := flat_empty hp h
    exact check_flat hn he hp.2.2.1 hp.1 hp.2.1 (hf p a b hp he)
  have h₀ := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have h₁ := hp.2.2.2.2
  exact hz p a b hp (by omega)

theorem cutoff_from_two (hn : 0 < n)
    (ht : 3 ≤ Fintype.card A → 5 ≤ n → Shares A n ∧ Last A n) : Conclusion A n :=
  from_tied hn (fun hm hk => assemble_tie hn (ht hm hk).1 (ht hm hk).2)

/-- The full-support, equal-rival case of the derivative test, with no
additional hypotheses on the number of candidates or sample size. -/
theorem full (hn : 0 < n) {q : Dist A} (hb : 0 < q.val b) (hba : q.val b < q.val a)
    (hr : ∀ j, j ≠ a → q.val j = q.val b) :
    1 - law (P A n) q.val a + law (P A n) q.val b <
      (cutoff A n + (q.val a-q.val b)) * change (P A n) q (move b a) b := by
  have hc : Pack.thin q b = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    have ht := (Pack.thin_iff.mp hj).2
    by_cases h : j = a
    · rw [h] at ht; exact hba.not_ge ht.le
    exact ht.ne (hr j h)
  obtain ⟨p,r,hp,hr',hu,hq⟩ := to_tie hb hba (fun j h => (hr j h).le) (by simp [hc])
  have hconst (j : A) : p.val j = p.val b := by
    by_cases h : j = a
    · rw [h,hp.2.2.1]
    have ht := hr j h
    rw [hq] at ht
    simp only [mix,pure,if_neg (Ne.symm h),if_neg hp.1,mul_zero,add_zero] at ht
    exact mul_left_cancel₀ hr'.ne' ht
  have hu' : p.val b = u A := by
    have ht := p.total
    simp_rw [hconst] at ht
    rw [sum_const,nsmul_eq_mul,card_univ] at ht
    exact mul_left_cancel₀ (size_pos A).ne' (ht.trans (size_u A).symm)
  have hu'' : p.val = (uniform A).val := funext fun j => (hconst j).trans hu'
  rw [hu''] at hq
  exact mix_test hn (u_pos A) rfl hq hr' hu (check_uniform hn hp.1) hb hba

end Votes.Phase.Force
#print axioms Votes.Phase.Force.full
#print axioms Votes.Phase.Force.cutoff_from_two

