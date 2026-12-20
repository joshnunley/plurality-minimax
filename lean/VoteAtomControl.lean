import VoteAtomMargin

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def MarginCap (p : Dist A) (a b : A) (l : ℕ) (P₀ : ℝ) :=
  ∀ j, At (winMass (l:=l) p a b 0) (gap a b) j ≤ P₀

def Spread (p : Dist A) (a b : A) (n l : ℕ) :=
  ∃ P₀ : ℝ, 0 < P₀ ∧ MarginCap p a b l P₀ ∧
    2*P₀*residualMass p b ≤ ((n:ℝ)*cutoff A n/l)*(chance p a l 0 b-P₀)

theorem win_spread {P₀ : ℝ} (p : Dist A) (hne : a ≠ b)
    (hp : 0 ≤ P₀) (hm : MarginCap p a b l P₀)
    (hl : 0 < chance p a l 0 b - chance p a l t b) (hh : 0 < chance p a l t b) :
    (chance p a l 0 b - chance p a l t b) * chance p a l t b *
      (chance p a l 0 b - P₀) ≤
      2*P₀*(chance p a l t b *
        (∑ x : Sample A l, ((t-gap a b x:ℕ):ℝ)*winMass p a b 0 x) +
        (chance p a l 0 b - chance p a l t b) *
        (∑ x : Sample A l, ((gap a b x-t:ℕ):ℝ)*winMass p a b 0 x)) := by
  let f := fun x : Sample A l => winMass p a b 0 x - winMass p a b t x
  have hf (x : Sample A l) : 0 ≤ f x := sub_nonneg.mpr (winMass_le p hne t x)
  have he : ∑ x, f x = chance p a l 0 b - chance p a l t b := by unfold f;rw [sum_sub_distrib];rfl
  have hv := split_spread hf (winMass_nn p a b t)
    (fun i => (sub_add_cancel (winMass p a b 0 i) (winMass p a b t i)).symm)
    (hl.trans_eq he.symm) hh hp hm t
  rw [he,show (∑ x : Sample A l, winMass p a b t x) = chance p a l t b from rfl,
    sub_add_cancel] at hv
  exact hv

theorem enough_from_spread (hp : Profile p a b) (hl : 0 < l) (hn : l ≤ n)
    (ht : 1 ≤ cutoff A l * change (P A l) p (move b a) b)
    (hm : Spread p a b n l) (t : ℕ) : Enough p a b n l t := by
  obtain ⟨P₀,h₀,hcap,hc⟩ := hm
  let d := (n:ℝ)*cutoff A n/l
  have hv : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have hd : 0 < d := div_pos (mul_pos (Nat.cast_pos.mpr (hl.trans_le hn))
    (cutoff_pos (hl.trans_le hn))) hv
  have he : d*l = n*cutoff A n := div_mul_cancel₀ _ hv.ne'
  have h₁ : p.val b ≤ d*Force.score p a b l 0 := by
    have hs := scale_tie hp hl hn ht
    rw [←score_zero,←he] at hs
    apply le_of_mul_le_mul_left _ hv
    linarith only [hs]
  by_contra! hb
  unfold Enough at hb
  have h₂ : d*Force.score p a b l t < p.val b*compareAt p a b l t := by
    rw [←he] at hb
    apply lt_of_mul_lt_mul_left _ hv.le
    linarith only [hb]
  have hy := h₂.trans_le (price_compare hp hl t)
  have hx : (1-residualMass p b)*(chance p a l 0 b - chance p a l t b) <
      d*(Force.score p a b l 0 - Force.score p a b l t) := by
    linarith only [h₁,h₂,loss_lb hp hl t]
  have hh : 0 < chance p a l t b := lt_of_le_of_lt (mul_nonneg hd.le
    ((mul_nonneg (Nat.cast_nonneg _) (chance_nn _ _ _ _ _)).trans (kept_score p hp.1 l t))) hy
  have hlow : 0 < chance p a l 0 b - chance p a l t b := by
    have hs := mul_le_mul_of_nonneg_left (lost_score p hp.1 l t) hd.le
    rcases (sub_nonneg.mpr (chance_le p hp.1 l t)).eq_or_lt with hz|hz
    · rw [←hz] at hx hs
      linarith only [hx,hs]
    exact hz
  have hw := win_spread p hp.1 h₀.le hcap hlow hh
  have hf : chance p a l 0 b - chance p a l t b + chance p a l t b = chance p a l 0 b :=
    sub_add_cancel _ _
  rw [←low_cost p hp.1 l t] at hx
  rw [←high_cost p hp.1 l t] at hy
  exact split_protect hlow hh hd h₀ (by rw [hf];exact hc)
    (by rw [hf];exact hw) hx hy

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.win_spread
#print axioms Votes.Phase.Sparse.enough_from_spread

