import VoteAtomSpread

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

/-- Two-sided dispersion around the threshold. The boundary mass
may be split arbitrarily between the two parts. -/
theorem split_algebra {L H u v P₀ X Y : ℝ}
    (hl : 0 < L) (hh : 0 < H) (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ P₀)
    (hc : L+H-P₀ ≤ u+v)
    (hx : u^2+P₀*u ≤ 2*P₀*X) (hy : v^2+P₀*v ≤ 2*P₀*Y) :
    L*H*(L+H-P₀) ≤ 2*P₀*(H*X+L*Y) := by
  have ha : L*H*(u+v)^2 ≤ (L+H)*(H*u^2+L*v^2) := by
    linarith only [sq_nonneg (H*u-L*v)]
  have hb : L*H*(u+v) ≤ (L+H)*(H*u+L*v) := by
    linarith only [mul_nonneg (sq_nonneg H) hu,mul_nonneg (sq_nonneg L) hv]
  have hd : (L+H)*(L+H-P₀) ≤ (u+v)*(u+v+P₀) := by
    have h₁ : L+H ≤ u+v+P₀ := by linarith only [hc]
    exact (mul_le_mul_of_nonneg_left hc (add_pos hl hh).le).trans
      (by rw [mul_comm];exact mul_le_mul_of_nonneg_left h₁ (add_nonneg hu hv))
  have he := mul_le_mul_of_nonneg_left hd (mul_pos hl hh).le
  have hf := mul_le_mul_of_nonneg_left hb hp
  have hg := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hx hh.le) (mul_le_mul_of_nonneg_left hy hl.le)) (add_pos hl hh).le
  apply le_of_mul_le_mul_left _ (add_pos hl hh)
  linarith only [ha,he,hf,hg]

theorem split_protect {L H P₀ X Y s : ℝ}
    (hl : 0 < L) (hh : 0 < H) (hd : 0 < d) (hp : 0 < P₀)
    (hc : 2*P₀*r ≤ d*(L+H-P₀))
    (he : L*H*(L+H-P₀) ≤ 2*P₀*(H*X+L*Y))
    (hx : d*(s*L-X) > (1-r)*L)
    (hy : d*(s*H+Y) < H) : False := by
  have hb : d*(H*X+L*Y) < L*H*r := by
    linarith only [mul_lt_mul_of_pos_left hx hh,mul_lt_mul_of_pos_left hy hl]
  linarith only [mul_le_mul_of_nonneg_left hc (mul_pos hl hh).le,
    mul_le_mul_of_nonneg_left he hd.le,mul_lt_mul_of_pos_left hb hp]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.split_algebra
#print axioms Votes.Phase.Sparse.split_protect

