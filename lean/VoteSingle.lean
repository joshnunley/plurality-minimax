import VoteTiltBox
import VoteExtend

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} {p : A → ℝ} {t s u : ℝ} {k : ℕ} {x y : ℤ}

theorem tilt_unit (u : ℝ) : tilt u unitRow = unitRow := by
  funext i
  by_cases hi : i = 0 <;> simp [tilt,unitRow,hi]

theorem ways_tilt (hp : ∀ a, 0 ≤ p a) (S : List A) (hk : 0 < k)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hu : 1 ≤ u) (ht : u*s ∈ Set.Icc (0:ℝ) 1) :
    Lower (ways p S k (u*s)) (tilt u (ways p S k s)) := by
  have hu' := zero_le_one.trans hu
  induction S with
  | nil =>
    change Lower unitRow (tilt u unitRow)
    rw [tilt_unit]
    exact Lower.refl _
  | cons a S ih =>
    change Lower (conv (box (p a) k (u*s)) (ways p S k (u*s)))
      (tilt u (conv (box (p a) k s) (ways p S k s)))
    have he : Starts (ways p S k s) := fun _ h => ways_neg p S k s h
    rw [tilt_conv u (box_short _ _ _) (box_starts _ _ _) he]
    exact (box_tilted (hp a) hk hu hs.1).combine (box_good (hp a) ht k)
      (tilt_good hu' (box_starts _ _ _) (box_good (hp a) hs k))
      (ways_good hp ht S k) (tilt_good hu' he (ways_good hp hs S k)) ih

/-- On increasing the priority parameter from s to t, the one-ballot
coefficient ratio rises by at most the factor t/s. This is a finite
likelihood-ratio comparison and handles zero coefficients. -/
theorem single_step (hp : ∀ a, 0 ≤ p a) (S : List A) (hk : 0 < k)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hst : s ≤ t) (x : ℤ) :
    s * (ways p S k t (x+1) * ways p S k s x) ≤
    t * (ways p S k t x * ways p S k s (x+1)) := by
  by_cases hx : x < 0
  · simp [ways_neg p S k s hx,ways_neg p S k t hx]
  rcases hs.1.eq_or_lt with he|he
  · rw [←he,zero_mul]
    exact mul_nonneg ht.1 (mul_nonneg ((ways_good hp ht S k).nn _)
      ((ways_good hp (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩) S k).nn _))
  let u := t/s
  have hu : 1 ≤ u := (one_le_div he).mpr hst
  have hv : u*s = t := div_mul_cancel₀ _ he.ne'
  have h := (ways_tilt hp S hk hs hu (hv.symm ▸ ht : u*s ∈ Set.Icc (0:ℝ) 1)).lr
    x (x+1) (by omega)
  rw [hv,tilt,tilt,show (x+1).toNat=x.toNat+1 by omega,pow_succ] at h
  apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans_le hu) x.toNat)
  have hj := mul_le_mul_of_nonneg_left h he.le
  have hj' : s * (ways p S k t x * (u^x.toNat * u * ways p S k s (x+1))) =
      u^x.toNat * (t * (ways p S k t x * ways p S k s (x+1))) := by
    conv_rhs => enter [2,1];rw [←hv]
    ring
  rw [hj'] at hj
  linarith only [hj]

end Votes.Caps
#print axioms Votes.Caps.single_step

