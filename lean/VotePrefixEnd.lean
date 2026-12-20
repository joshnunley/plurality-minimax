import VotePrefixCutoff

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem prescribed (l t : ℕ) :
    ∃ s : Fin (l+t) → Bool, times s = (t:ℝ) := by
  induction t with
  | zero => exact ⟨fun _ => false,by simp [times]⟩
  | succ t ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨Fin.cons true s,?_⟩
    change times (n:=l+t+1) (Fin.cons true s) = (↑(t+1):ℝ)
    rw [times,Fin.sum_univ_succ,Nat.cast_succ,add_comm]
    simp [times] at hs ⊢
    exact hs

theorem enough_from_check (hp : Profile p a b) (hh : Check p a b n) (he : n=l+t) :
    Enough p a b n l t := by
  subst n
  obtain ⟨s,hs⟩ := prescribed l t
  obtain ⟨l',t',he,hs',hb,hg⟩ := block hp s
  have het : t=t' := by exact_mod_cast hs.symm.trans hs'
  subst t'
  have hel : l=l' := by omega
  subst l'
  have h := hh s
  change p.val b * balance p a b s ≤ cutoff A (l+t) * gain p a s b at h
  rw [hb] at h
  have hh₁ := mul_nonneg hp.2.1.le (compare_nn p a b l t)
  have hh₂ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (l+t))
  rw [Nat.cast_add] at hh₂
  rw [Enough,←hg,Nat.cast_add]
  linarith only [hh₂,mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hh₁]

theorem end_total {W : Finset A} (hf : Fits p W b e 1) (hp : Profile p a b)
    (h : Enough p a b n l t) :
    0 ≤ ∑ z : Sample A l × A,
      mass (mask W) z.1 * mask W z.2 * chargeWord a b n t z.1 z.2 := by
  apply nonneg_of_mul_nonneg_right _ (pow_pos hp.2.1 (l+1))
  rw [mul_sum]
  rw [Enough,←sub_nonneg,←word_balance] at h
  refine h.trans (le_of_eq (sum_congr rfl fun z _ => ?_))
  rw [sample_tilt hf,hf z.2,pow_succ,one_pow,one_pow]
  ring

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.prescribed
#print axioms Votes.Phase.Sparse.enough_from_check
#print axioms Votes.Phase.Sparse.end_total

