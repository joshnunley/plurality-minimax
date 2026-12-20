import VoteChargeCriterion

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def Exception (p : Dist A) (a b : A) (n : ℕ) :=
  ∀ l t : ℕ, n = l+t → 5 ≤ l → Window p b n l t → Enough p a b n l t

theorem reduced_at_tie (hp : Profile p a b) (hn : 9 ≤ n)
    (ht : NeedTie p a b n) (hx : Exception p a b n) : Reduced p a b n := by
  intro s
  obtain ⟨l,t,he,hs,hb,hg⟩ := block hp s
  rw [hs,hb,hg,show (n:ℝ)-t = l by rw [he,Nat.cast_add,add_sub_cancel_right]]
  have hv : l ≤ n := by omega
  by_cases h : l < t
  · rw [automatic p hp.1 h,mul_zero,←hg]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cutoff_pos (by omega : 0<n)).le)
      (gain_positive hp _)
  have hl : 5 ≤ l := by omega
  have h₀ : 0 < l := by omega
  by_cases hu : l ≤ t^2
  · exact forced_large hp h₀ hv (large_block A h₀ hv hu)
  exact (window_or (t:=t) hp h₀ hv (ht l t he hl (lt_of_not_ge hu))).elim
    (hx l t he hl) id

/-- Once the tied comparison holds, the auxiliary test on boosted
counts is needed only for residual shares exceeding the budget. -/
theorem cutoff_from_ties (hn : 9 ≤ n)
    (ht : 3 ≤ Fintype.card A → 9 ≤ n → ∀ (p : Dist A) (a b : A), Profile p a b →
      NeedTie p a b n ∧ (¬Budget p b n → Exception p a b n)) : Conclusion A n := by
  have h₉ : 9 ≤ n := by omega
  apply Pack.cutoff_from_packed (by omega)
  intro hm _ q a b hb hab hmax hc
  obtain ⟨p,r,hp,hr,hu,hq⟩ := to_tie hb hab hmax hc
  obtain ⟨htie,hx⟩ := ht hm h₉ p a b hp
  by_cases h : Budget p b n
  · exact paid_by_lead hp h₉ hq hr hu hb hab htie h
  have hpaid := from_reduced (by omega) hp hq hr hu (reduced_at_tie hp h₉ htie (hx h))
  have hd : 0 < change (P A n) q (move b a) b := by
    rw [reverse_change];exact neg_pos.mpr ((transfers (by omega)).strict q a b hb hab)
  exact hpaid.trans_lt (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (sub_pos.mpr hab)) hd)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.cutoff_from_ties

