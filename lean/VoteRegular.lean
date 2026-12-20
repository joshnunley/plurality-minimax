import VoteLid

open Finset Function
noncomputable section
namespace Votes.Caps

structure Regular (f : Row) : Prop where
  nn : Nonneg f
  short : Short f
  shape : Shape f

variable {f g u v : Row} {p s t : ℝ} {k l : ℕ}

theorem Regular.combine (hf : Regular f) (hg : Regular g) : Regular (conv f g) :=
  ⟨conv_nn hf.short hf.nn hg.nn,hf.short.conv hg.short,
    hf.shape.convolve hg.shape hf.short⟩

theorem box_good (hp : 0 ≤ p) (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    Regular (box p k t) :=
  ⟨box_nn hp ht k,box_short p k t,box_shape hp ht k⟩

structure Lower (f g : Row) : Prop where
  mono : ∀ i, f i ≤ g i
  lr : Below f g

theorem Lower.refl (f : Row) : Lower f f :=
  ⟨fun _ => le_rfl,fun _ _ _ => (mul_comm _ _).le⟩

theorem Lower.then_le (hf : Regular f) (hv : Regular v)
    (hfg : Lower f g) (hgv : Lower g v) : Lower f v :=
  ⟨fun i => (hfg.mono i).trans (hgv.mono i),hfg.lr.chain hf.nn hv.nn hgv.lr hfg.mono⟩

theorem Lower.right (hf : Regular f) (hg : Regular g) (hu : Regular u)
    (h : Lower f g) : Lower (conv f u) (conv g u) :=
  ⟨conv_mono hf.short hg.short h.mono hu.nn,
    h.lr.conv_right hf.short hg.short hu.shape⟩

theorem Lower.left (hf : Regular f) (hg : Regular g) (hu : Regular u)
    (h : Lower f g) : Lower (conv u f) (conv u g) := by
  rw [conv_comm u,conv_comm u]
  exact h.right hf hg hu

theorem Lower.combine (hf : Regular f) (hg : Regular g) (hu : Regular u) (hv : Regular v)
    (h : Lower f g) (i : Lower u v) : Lower (conv f u) (conv g v) :=
  (h.right hf hg hu).then_le (hf.combine hu) (hg.combine hv) (i.left hu hv hg)

theorem box_lower (hp : 0 ≤ p) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : Before k s l t) : Lower (box p k s) (box p l t) :=
  ⟨box_mono hp hs ht h,box_below hp hs ht h⟩

/-- Transfer between two totals, toward balance, with a larger cap
on the receiving side. This includes the case of a full exchange. -/
theorem Lower.balance (hf : Regular f) (hg : Regular g) (h : Lower f g)
    {a b c d : ℤ} (hab : a ≤ b) (hac : a ≤ c) (he : a+d=b+c) :
    f d * g a ≤ f b * g c := by
  rcases (hf.nn d).eq_or_lt with hz|hp
  · rw [←hz,zero_mul];exact mul_nonneg (hf.nn _) (hg.nn _)
  apply le_of_mul_le_mul_left _ (hp.trans_le (h.mono d))
  linarith only [mul_le_mul_of_nonneg_left (h.lr b d (by omega)) (hg.nn c),
    mul_le_mul_of_nonneg_left (hg.shape a b c d hab hac he) (hf.nn d)]

theorem conv_exchange (hf : Short f) (hg : Short g) (u : Row) :
    conv f (conv g u) = conv g (conv f u) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  funext n
  simp only [conv_eq hs,conv_eq ht,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sub_right_comm,mul_left_comm]

end Votes.Caps
#print axioms Votes.Caps.Lower.balance

