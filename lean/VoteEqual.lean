import VoteSingle
import VoteMixture

open Finset Function
noncomputable section
namespace Votes.Caps

theorem equal_pair {S T : Row} (hs : Regular S) (ht : Regular T) (hst : Lower S T)
    {x y : ℤ} (hxy : x ≤ y) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u * (T (x+1) * S x) ≤ v * (T x * S (x+1))) :
    u * (S x * T (y+1)) + v * (T x * S (y+1)) ≤
    u * (S y * T (x+1)) + v * (T y * S (x+1)) := by
  rcases (hs.nn x).eq_or_lt with he|hp
  · have h₁ := hst.balance hs ht (a:=x) (b:=x+1) (c:=y) (d:=y+1)
      (by omega) hxy (by omega)
    rw [←he]
    linarith only [mul_le_mul_of_nonneg_left h₁ hv,
      mul_nonneg hu (mul_nonneg (hs.nn y) (ht.nn (x+1)))]
  have h₁ := ht.shape.step hxy (show (0:ℤ) ≤ 1 by omega)
  have h₂ := hs.shape.step hxy (show (0:ℤ) ≤ 1 by omega)
  have h₃ := mul_nonneg (sub_nonneg.mpr (hst.lr x y hxy)) (sub_nonneg.mpr h)
  apply le_of_mul_le_mul_left _ (mul_pos hp (hp.trans_le (hst.mono x)))
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ (mul_nonneg hu (sq_nonneg (S x))),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hv (sq_nonneg (T x)))]

variable {A : Type} {p : A → ℝ} {k : ℕ} {x y : ℤ}

/-- Equal capacities on the two rows. No positivity of the outside
coefficients is needed at either endpoint. -/
theorem equal_mix (hp : ∀ a, 0 ≤ p a) (S : List A) (hk : 0 < k) (hxy : x ≤ y) :
    avg (tieRow p S k x) * avg (joinRow p S k (y+1)) ≤
    avg (tieRow p S k y) * avg (joinRow p S k (x+1)) := by
  apply avg_pair (tie_cont ..) (join_cont ..) (tie_cont ..) (join_cont ..)
  intro s hs t ht hst
  have h₁ := ways_good hp hs S k
  have h₂ := ways_good hp ht S k
  have h₃ := ways_le hp hs ht (show Before k s k t from Or.inr ⟨rfl,hst⟩) S
  have h₄ := mul_le_mul (single_step hp S hk hs ht hst x) (sub_le_sub_left hst 1)
    (sub_nonneg.mpr ht.2) (mul_nonneg ht.1 (mul_nonneg (h₂.nn _) (h₁.nn _)))
  have h := equal_pair h₁ h₂ h₃ hxy (mul_nonneg hs.1 (sub_nonneg.mpr ht.2))
    (mul_nonneg ht.1 (sub_nonneg.mpr hs.2)) (by linarith only [h₄])
  unfold tieRow joinRow
  linarith only [h]

end Votes.Caps
#print axioms Votes.Caps.equal_mix

