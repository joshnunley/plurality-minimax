import VoteMixedAvg
import VoteEqual

open Finset Function
noncomputable section
namespace Votes.Caps

variable {X U Y V L K M N : Fn} {a c d : ℝ}

/-- An upper bound on the cost of a pair of mixed deficits after
integration over independent priorities. -/
theorem mixed_integral (hx : PolyNN X) (hu : PolyNN U) (hy : PolyNN Y) (hv : PolyNN V)
    (hl : PolyNN L) (hk : PolyNN K) (hm : PolyNN M) (hn : PolyNN N)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hd' : a-c ≤ d)
    (hmax : ∀ s ∈ Set.Icc (0:ℝ) 1, X s ≤ X 1)
    (h₁ : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      X s*Y t ≤ U s*V t ∧ U s*V t ≤ L s*M t ∧ U s*V t ≤ K s*N t)
    (h₂ : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, t ≤ s → U s*V t ≤ U t*V s) :
    a * (TT X * B Y) + c * (TB U * T V) ≤
    a * (T L * TB M) + c * (B K * TT N) + d * (X 1 * B Y / 6) := by
  let G := fun t => X 1 * Y t
  have hg : PolyNN G := (PolyNN.const (hx.nn zero_le_one)).mul hy
  let W : Plane := fun s t => d * triangle G s t
  have hw : Continuous (uncurry W) := continuous_const.mul (triangle_cont hg.cont)
  have ht : square W ≤ d * (X 1 * B Y / 6) := by
    have h := triangle_bound hg
    rw [show B G = X 1 * B Y from B_scale _ _] at h
    unfold W
    rw [square_left]
    exact mul_le_mul_of_nonneg_left h hd
  rw [←mixcost_int a c hx hu hy hv,←mixpay_int a c hl hk hm hn]
  refine le_trans ?_ (add_le_add (le_refl _) ht)
  have hp := mixpay_cont a c hl hk hm hn
  rw [←square_add hp hw]
  refine square_pair (g:=fun s t => mixpay a c L K M N s t + W s t)
    (mixcost_cont a c hx hu hy hv) (hp.add hw) ?_
  intro s hs t ht hts
  obtain ⟨b₁,b₂,b₃⟩ := h₁ s hs t ht
  obtain ⟨c₁,c₂,c₃⟩ := h₁ t ht s hs
  have hb := two_sides ha hc hd hd' hs ht hts (mul_nonneg (hx.nn hs.1) (hy.nn ht.1))
    b₁ b₂ b₃ c₁ c₂ c₃ (h₂ s hs t ht hts)
    (mul_le_mul_of_nonneg_right (hmax s hs) (hy.nn ht.1))
  simp only [mixcost_eq,mixpay_eq,W,triangle,G,max_eq_left (sub_nonneg.mpr hts),
    max_eq_right (sub_nonpos.mpr hts)]
  linarith only [hb]

theorem mixed_equal (hx : PolyNN X) (hy : PolyNN Y) (hl : PolyNN L) (hm : PolyNN M)
    (h : T X * B Y ≤ T L * B M) :
    TT X * B Y ≤ T L * TB M + X 1 * B Y / 6 := by
  have ht := (estimates hx).1
  have hb := (estimates hm).2.1
  linarith only [mul_le_mul_of_nonneg_right ht (B_nonneg hy),
    mul_le_mul_of_nonneg_left hb (T_nonneg hl),h]

end Votes.Caps
#print axioms Votes.Caps.mixed_integral
#print axioms Votes.Caps.mixed_equal

