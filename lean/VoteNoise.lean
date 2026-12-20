import VoteCounts

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

/-! Implement independent replacement as a Markov kernel, so the argument covers
order-sensitive downstream rules as well as functions of the counts. -/

section Kernel
omit [DecidableEq A]

def trans (K : A → Dist A) (x y : Sample A n) : ℝ :=
  ∏ k, (K (x k)).val (y k)

theorem trans_total (K : A → Dist A) (x : Sample A n) :
    ∑ y, trans K x y = 1 := by
  unfold trans
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => A) (fun k i => (K (x k)).val i)]
  simp [Dist.total]

def precompose (R : Rule A n) (K : A → Dist A) : Rule A n := fun x =>
  { val := fun i => ∑ y, trans K x y * (R y).val i
    nn := fun _ => sum_nonneg fun y _ =>
      mul_nonneg (prod_nonneg fun k _ => (K (x k)).nn _) ((R y).nn _)
    total := by
      rw [sum_comm]
      simp_rw [← mul_sum, Dist.total, mul_one]
      exact trans_total K x }

def channel (K : A → Dist A) (p : Dist A) : Dist A where
  val j := ∑ i, p.val i * (K i).val j
  nn _ := sum_nonneg fun i _ => mul_nonneg (p.nn i) ((K i).nn _)
  total := by rw [sum_comm]; simp_rw [← mul_sum, Dist.total, mul_one, p.total]

theorem channel_mass (K : A → Dist A) (p : Dist A) (y : Sample A n) :
    ∑ x, mass p.val x * trans K x y = mass (channel K p).val y := by
  simp only [mass, trans, ← prod_mul_distrib, channel]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => A)
    (fun k i => p.val i * (K i).val (y k))).symm

theorem channel_law (R : Rule A n) (K : A → Dist A) (p : Dist A) (i : A) :
    law (precompose R K) p.val i = law R (channel K p).val i := by
  simp only [law, precompose, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, channel_mass]

end Kernel

variable [Nonempty A]

def replace (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (i : A) : Dist A where
  val j := a * (pure i).val j + (1 - a) * u A
  nn j := add_nonneg (mul_nonneg ha ((pure i).nn j))
    (mul_nonneg (sub_nonneg.mpr hb) (u_pos A).le)
  total := by
    have hu : ∑ _ : A, u A = 1 := (uniform A).total
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, Dist.total, hu]
    ring

theorem replace_val (p : Dist A) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (i : A) :
    (channel (replace a ha hb) p).val i = a * p.val i + (1 - a) * u A := by
  simp only [channel, replace, mul_add, sum_add_distrib, ← sum_mul, p.total, one_mul]
  simp [pure, mul_ite, mul_comm a]

theorem risk_transport (R : Rule A n) (p : Dist A) {a : ℝ} (ha : 0 ≤ a)
    (hb : a ≤ 1) (d : ℝ) (i : A) :
    risk R (channel (replace a ha hb) p).val (a * d) i =
      a * risk (precompose R (replace a ha hb)) p.val d i := by
  let s := channel (replace a ha hb) p
  have he : ∑ j, s.val j * law R s.val j =
      a * ∑ j, p.val j * law R s.val j + (1 - a) * u A := by
    conv_lhs => arg 2; ext j; lhs; rw [show s.val j = _ from replace_val p ha hb j]
    simp only [add_mul, mul_assoc a, sum_add_distrib, ← mul_sum, sum_law R _ s.total, mul_one]
  unfold risk
  simp only [channel_law]
  rw [he, replace_val]
  unfold s
  ring

theorem scale_rule {R : Rule A n} {a : ℝ} (ha : 0 < a) (hb : a ≤ 1)
    {d B : ℝ} (h : Bounds R (a * d) (a * B)) :
    Bounds (precompose R (replace a ha.le hb)) d B := by
  intro p i
  apply le_of_mul_le_mul_left _ ha
  rw [← risk_transport]
  exact h _ i

omit [DecidableEq A] in
theorem minimax_of_benchmark {R : Rule A n} {d : ℝ} (h : Bounds R d (bench A d)) :
    Minimax R d := fun _ _ hs p i => (h p i).trans (benchmark hs)

/-- A benchmark rule at any positive ambiguity gives minimax rules at all
larger ambiguities. The retention rate is forced for this construction
when starting from Plurality at its critical slope. -/
theorem above {R : Rule A n} {c d : ℝ} (hc : 0 < c) (hd : c ≤ d)
    (h : Bounds R c (bench A c)) :
    ∃ ha : 0 ≤ c / d, ∃ hb : c / d ≤ 1,
      let S := precompose R (replace (c / d) ha hb)
      Bounds S d (bench A d) ∧ Minimax S d := by
  have hp := hc.trans_le hd
  have ha := div_pos hc hp
  have hb := (div_le_one hp).mpr hd
  refine ⟨ha.le, hb, ?_⟩
  have hs : Bounds (precompose R (replace (c / d) ha.le hb)) d (bench A d) := by
    apply scale_rule ha hb
    rw [bench, ← mul_assoc, div_mul_cancel₀ _ hp.ne']
    exact h
  exact ⟨hs, minimax_of_benchmark hs⟩

end Votes

#print axioms Votes.channel_law
#print axioms Votes.risk_transport
#print axioms Votes.above
