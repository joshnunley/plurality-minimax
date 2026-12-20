import VoteStack

open Finset Function
noncomputable section
namespace Votes.Caps

def tilt (u : ℝ) (f : Row) : Row := fun i => u^i.toNat * f i

def Starts (f : Row) := ∀ i, i < 0 → f i = 0

variable {f g : Row} {u : ℝ} {k : ℕ} {t s p : ℝ}

theorem tilt_prod (u : ℝ) (hf : Starts f) (hg : Starts g) (i j : ℤ) :
    tilt u f i * tilt u g j = u^(i+j).toNat * (f i * g j) := by
  unfold tilt
  by_cases hi : i < 0
  · simp [hf i hi]
  by_cases hj : j < 0
  · simp [hg j hj]
  rw [show (i+j).toNat = i.toNat+j.toNat by omega,pow_add]
  ring

theorem tilt_conv (u : ℝ) (hs : Short f) (hf : Starts f) (hg : Starts g) :
    tilt u (conv f g) = conv (tilt u f) (tilt u g) := by
  obtain ⟨S,hS⟩ := hs
  have hT : ∀ i, tilt u f i ≠ 0 → i ∈ S :=
    fun i hi => hS i (right_ne_zero_of_mul hi)
  funext n
  rw [conv_eq hT,tilt,conv_eq hS,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [tilt_prod u hf hg,add_sub_cancel]

theorem tilt_good (hu : 0 ≤ u) (hf : Starts f) (hr : Regular f) :
    Regular (tilt u f) := by
  refine ⟨fun i => mul_nonneg (pow_nonneg hu _) (hr.nn i),?_,?_⟩
  · obtain ⟨S,hS⟩ := hr.short
    exact ⟨S,fun i hi => hS i (right_ne_zero_of_mul hi)⟩
  intro a b c d hab hac he
  rw [tilt_prod u hf hf,tilt_prod u hf hf,he]
  exact mul_le_mul_of_nonneg_left (hr.shape _ _ _ _ hab hac he) (pow_nonneg hu _)

theorem box_starts (p : ℝ) (k : ℕ) (t : ℝ) : Starts (box p k t) := by
  intro i hi
  simp [box,atom,hi.not_ge]

theorem tilt_boundary (hk : 0 < k) (hu : 1 ≤ u) (hs : 0 ≤ s) :
    u*s ≤ u^k*s :=
  mul_le_mul_of_nonneg_right (le_self_pow₀ hu hk.ne') hs

theorem box_tilt_mono (hp : 0 ≤ p) (hk : 0 < k) (hu : 1 ≤ u) (hs : 0 ≤ s)
    (i : ℤ) : box p k (u*s) i ≤ tilt u (box p k s) i := by
  rw [tilt,box,box,mul_left_comm (u^_)]
  apply mul_le_mul_of_nonneg_left _ (atom_nn hp i)
  unfold lid
  split
  · rw [mul_one];exact one_le_pow₀ hu
  split
  · subst i;rw [Int.toNat_natCast];exact tilt_boundary hk hu hs
  rw [mul_zero]

theorem box_tilted (hp : 0 ≤ p) (hk : 0 < k) (hu : 1 ≤ u) (hs : 0 ≤ s) :
    Lower (box p k (u*s)) (tilt u (box p k s)) := by
  refine ⟨box_tilt_mono hp hk hu hs,?_⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl|h
  · exact le_rfl
  by_cases hj : j ≤ k
  · have hi : i < k := h.trans_le hj
    have ha : box p k (u*s) i = atom p i := by simp [box,lid,hi]
    have hb : box p k s i = atom p i := by simp [box,lid,hi]
    rw [ha,show tilt u (box p k s) i = u^i.toNat * atom p i by rw [tilt,hb]]
    by_cases e : i < 0
    · simp [show atom p i = 0 by simp [atom,e.not_ge]]
    have hl : u^i.toNat * box p k (u*s) j ≤ tilt u (box p k s) j := by
      rw [box,tilt,box,mul_left_comm,mul_left_comm (u^j.toNat)]
      apply mul_le_mul_of_nonneg_left _ (atom_nn hp _)
      rcases hj.eq_or_lt with rfl|h'
      · simp only [lid,lt_self_iff_false,↓reduceIte,Int.toNat_natCast]
        rw [←mul_assoc,←pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu (by omega)) hs
      simp only [lid,if_pos h',mul_one]
      exact pow_le_pow_right₀ hu (by omega)
    linarith only [mul_le_mul_of_nonneg_left hl (atom_nn hp i)]
  have hn : lid k s j = 0 := by simp [lid,show ¬j < (k:ℤ) by omega,show j ≠ k by omega]
  have hn' : lid k (u*s) j = 0 := by simp [lid,show ¬j < (k:ℤ) by omega,show j ≠ k by omega]
  simp [tilt,box,hn,hn']

end Votes.Caps
#print axioms Votes.Caps.box_tilted

