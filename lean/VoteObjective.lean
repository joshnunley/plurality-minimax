import VoteFace
import Mathlib.Analysis.Calculus.Deriv.Inv

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

namespace Small

def cost (R : Rule A n) (i : A) (r l e : ℝ) (y : A → ℝ) :=
  risk R y 0 i / (1 - law R y i) +
    l * (1 - r * law R y i) + e * (law R y i - 1)

def Admits (R : Rule A n) (s : Finset A) (i : A) (p : Dist A) :=
  OnFace s p ∧ (s.card : ℝ) * law R p.val i ≤ 1

def Best (R : Rule A n) (s : Finset A) (i : A) (l e : ℝ) (p : Dist A) :=
  ∀ q : Dist A, Admits R s i q →
    cost R i s.card l e q.val ≤ cost R i s.card l e p.val

variable {p : Dist A} {s : Finset A} {i : A} {R : Rule A n}
section
omit [DecidableEq A]

theorem below {r q : ℝ} (hr : 1 < r) (h : r * q ≤ 1) : q < 1 := by
  by_contra! hn
  nlinarith

theorem law_cts (R : Rule A n) (i : A) : Continuous (fun y => law R y i) := by
  unfold law mass
  fun_prop

theorem best_exists (hr : 1 < (s.card : ℝ)) (hp : Admits R s i p) (l e : ℝ) :
    ∃ q : Dist A, Admits R s i q ∧ Best R s i l e q := by
  let F := {y : A → ℝ | ∀ j : {a // a ∉ s}, y j = 0}
  let H := {y : A → ℝ | (s.card : ℝ) * law R y i ≤ 1}
  let K := (stdSimplex ℝ A ∩ F) ∩ H
  have hc : IsClosed F := by
    unfold F
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (continuous_apply j.val) continuous_const
  have hh : IsClosed H :=
    isClosed_le (continuous_const.mul (law_cts R i)) continuous_const
  have hk : IsCompact K := ((isCompact_stdSimplex ℝ A).inter_right hc).inter_right hh
  have hf (v : Dist A) (hv : Admits R s i v) : v.val ∈ K :=
    ⟨⟨⟨v.nn, v.total⟩, fun j => hv.1 j.val j.property⟩, hv.2⟩
  have hcts : ContinuousOn (cost R i s.card l e) K := by
    have hn (y : A → ℝ) (hy : y ∈ K) : 1 - law R y i ≠ 0 :=
      (sub_pos.mpr (below hr hy.2)).ne'
    exact (((risk_continuous R 0 i).continuousOn.div
      (continuous_const.sub (law_cts R i)).continuousOn hn).add
      (continuous_const.mul (continuous_const.sub
        (continuous_const.mul (law_cts R i)))).continuousOn).add
          (continuous_const.mul ((law_cts R i).sub continuous_const)).continuousOn
  obtain ⟨y, hy, hmax⟩ := hk.exists_isMaxOn ⟨_, hf p hp⟩ hcts
  exact ⟨⟨y,hy.1.1.1,hy.1.1.2⟩, ⟨fun j hj => hy.1.2 ⟨j,hj⟩,hy.2⟩,
    fun q hq => hmax (hf q hq)⟩

theorem cost_eq (R : Rule A n) (p : Dist A) (i : A) (r l e : ℝ) :
    cost R i r l e p.val = (p.val i - welfare R p) / (1 - law R p.val i) +
      l * (1 - r * law R p.val i) + e * (law R p.val i - 1) := by
  simp only [cost, risk, welfare, zero_mul, add_zero]

theorem cost_decreasing (R : Rule A n) (p : Dist A) (i : A) {l r t : ℝ}
    (hl : 0 ≤ l) (hr : t ≤ r) (e : ℝ) :
    cost R i r l e p.val ≤ cost R i t l e p.val := by
  unfold cost
  have h := mul_le_mul_of_nonneg_right hr (law_nn R p i)
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl h) hl)) le_rfl

end
end Small
end Votes

#print axioms Votes.Small.best_exists
