import VoteResidualCharge

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def Charged (p : Dist A) (a b : A) (n : ℕ) (w y : ℝ) :=
  ∀ s : Fin n → Bool, (w*((n:ℝ)-times s)-y*times s) *
    (p.val b*balance p a b s) ≤ n*cutoff A n*gain p a s b

def NeedTie (p : Dist A) (a b : A) (n : ℕ) :=
  ∀ l t : ℕ, n = l+t → 5 ≤ l → t^2 < l →
    1 ≤ cutoff A l * change (P A l) p (move b a) b

theorem linear_charge {w : ℝ} (hp : Profile p a b) (hn : 9 ≤ n)
    (ht : NeedTie p a b n) (hw : w ≤ 1) (hy : 0 ≤ y)
    (hc : (w-(1-residualMass p b))*(n*cutoff A n) ≤ y*(1-residualMass p b)) :
    Charged p a b n w y := by
  intro s
  obtain ⟨l,t,he,hs,hb,hg⟩ := block hp s
  rw [hs,hb,hg,show (n:ℝ)-t = l by rw [he,Nat.cast_add,add_sub_cancel_right]]
  have hh : 0 < n := by omega
  by_cases h : l < t
  · rw [automatic p hp.1 h,mul_zero,mul_zero,←hg]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cutoff_pos hh).le) (gain_positive hp _)
  have hl : 5 ≤ l := by omega
  have hv : l ≤ n := by omega
  have h₀ : 0 < l := by omega
  have h₁ := mul_nonneg hp.2.1.le (compare_nn p a b l t)
  have paid (e : Enough p a b n l t) :
      (w*l-y*t)*(p.val b*compareAt p a b l t) ≤ n*cutoff A n*Force.score p a b l t := by
    have hg' : w*l-y*t ≤ (l:ℝ) :=
      (sub_le_self _ (mul_nonneg hy (Nat.cast_nonneg _))).trans
        (mul_le_of_le_one_left (Nat.cast_nonneg _) hw)
    apply (mul_le_mul_of_nonneg_right hg' h₁).trans
    rw [←mul_assoc,mul_comm (l:ℝ)]
    exact e
  by_cases hu : l ≤ t^2
  · exact paid (forced_large hp h₀ hv (large_block A h₀ hv hu))
  have hd := ht l t he hl (lt_of_not_ge hu)
  rcases window_or (t:=t) hp h₀ hv hd with h|e
  · apply le_trans _ (fraction_paid hp h₀ hv hd t)
    apply mul_le_mul_of_nonneg_right _ h₁
    apply le_of_mul_le_mul_right _ (mul_pos (Nat.cast_pos.mpr hh : (0:ℝ)<n)
      (cutoff_pos (A:=A) hh))
    have h₂ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) l)
    have h₃ := mul_le_mul_of_nonneg_left h.1.le
      (mul_nonneg hy (Nat.cast_nonneg (α:=ℝ) l))
    have h₄ := mul_le_mul_of_nonneg_left (cutoff_subsample A h₀ hv)
      (mul_nonneg hy (Nat.cast_nonneg (α:=ℝ) t))
    linarith only [h₂,h₃,h₄]
  exact paid e

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.linear_charge

