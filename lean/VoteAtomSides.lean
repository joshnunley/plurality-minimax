import VoteAtomSplit

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

section
variable {I : Type} [Fintype I] {w : I → ℝ} {D : I → ℕ} {P₀ : ℝ}

theorem side_spread (hw : ∀ i, 0 ≤ w i)
    (h : ∀ k : ℕ, 0 < k → At w D k ≤ P₀) :
    ∃ u : ℝ, 0 ≤ u ∧ u = ∑ i, (if D i = 0 then 0 else w i) ∧
      u^2 + P₀*u ≤ 2*P₀*(∑ i, (D i:ℝ)*w i) := by
  let f := fun i => if D i = 0 then 0 else w i
  have hf (i : I) : 0 ≤ f i := by unfold f;split <;> simp [hw i]
  have hu (k : ℕ) (hk : 0 < k) : At f D k ≤ P₀ := by
    apply le_trans _ (h k hk)
    unfold At
    refine sum_le_sum fun i _ => ?_
    unfold f
    split_ifs <;> first | exact hw i | exact le_rfl
  refine ⟨∑ i, f i,sum_nonneg (fun i _ => hf i),rfl,?_⟩
  have ht := atom_spread hf hu (by intro i hi;simp [f,hi])
  have he (i : I) : (D i:ℝ)*f i = (D i:ℝ)*w i := by
    by_cases he : D i = 0 <;> simp [f,he]
  simp_rw [he] at ht
  exact ht

theorem split_spread {f g : I → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hw : ∀ i, w i = f i + g i)
    (hl : 0 < ∑ i, f i) (hh : 0 < ∑ i, g i)
    (hp : 0 ≤ P₀) (h : ∀ k : ℕ, At w D k ≤ P₀) (t : ℕ) :
    (∑ i, f i)*(∑ i, g i)*((∑ i, f i)+(∑ i, g i)-P₀) ≤
      2*P₀*((∑ i, g i)*(∑ i, ((t-D i:ℕ):ℝ)*w i) +
            (∑ i, f i)*(∑ i, ((D i-t:ℕ):ℝ)*w i)) := by
  have hn (i : I) : 0 ≤ w i := (add_nonneg (hf i) (hg i)).trans_eq (hw i).symm
  have h₁ (k : ℕ) (hk : 0 < k) : At w (fun i => t-D i) k ≤ P₀ := by
    apply le_trans _ (h (t-k))
    refine sum_le_sum fun i _ => ?_
    dsimp
    split_ifs <;> first | exact le_rfl | omega | exact hn i
  have h₂ (k : ℕ) (hk : 0 < k) : At w (fun i => D i-t) k ≤ P₀ := by
    apply le_trans _ (h (t+k))
    refine sum_le_sum fun i _ => ?_
    dsimp
    split_ifs <;> first | exact le_rfl | omega
  obtain ⟨u,hu,heu,hx⟩ := side_spread hn h₁
  obtain ⟨v,hv,hev,hy⟩ := side_spread hn h₂
  refine split_algebra hl hh hu hv hp ?_ hx hy
  rw [heu,hev,sub_le_iff_le_add]
  apply le_trans _ (add_le_add le_rfl (h t))
  rw [At,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [←hw i]
  split_ifs <;> first | omega | simp

end

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.split_spread

