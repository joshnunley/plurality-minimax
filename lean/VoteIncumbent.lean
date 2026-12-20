import VoteIncumbentEvent

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {i a j : A} {n : ℕ}

theorem incumbent_overturn {p q : A → ℝ} (hn : 0 < n) (hp : ∀ b, 0 ≤ p b)
    (he : ∀ b, b ≠ i → q b = p b) (ha : a ≠ i) (hj : j ≠ i) (haj : a ≠ j)
    (h₁ : p a = 1) {r : ℝ} (h₂ : p j = r⁻¹) (hr : 1 ≤ r) (hx : 1 ≤ p i)
    (hz : p i ≤ q i) :
    overturn p n i a * overturn q n i j ≤ overturn p n i j * overturn q n i a := by
  have hv (b : A) : ∀ c ∈ rest b i, q c = p c := fun c hc => he c (rest_iff.mp hc).1
  have hj' := split_rest ha haj.symm
  rw [erase_rest i j a] at hj'
  rw [overturn_eq (p:=p) (q:=p) (fun _ _ => rfl) ha.symm,
    overturn_eq (p:=p) (q:=p) (fun _ _ => rfl) hj.symm,
    overturn_eq (hv a) ha.symm,overturn_eq (hv j) hj.symm,
    he j hj,he a ha,rest_comm j i,rest_comm a i]
  simp_rw [event_perm p (split_rest hj haj),event_perm p hj']
  rw [mul_mul_mul_comm,mul_mul_mul_comm (n.factorial:ℝ) (event p (a::_) _ _ _)]
  let b : Boxes A := ⟨p,hp,((rest i a).erase j).toList,n⟩
  exact mul_le_mul_of_nonneg_left (b.incumbent_event (a:=a) (j:=j) hn h₁ h₂ hr hx hz)
    (mul_self_nonneg _)

theorem incumbent (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (hn : 0 < n) :
    Phase.Incumbent A n := by
  intro p q i a j h ha hj haj hjp hja hai
  obtain ⟨r,hr,hu,he,hs⟩ := h
  have hap := hjp.trans_le hja
  have ht := mul_pos hr hap
  let P := fun b => p.val b / p.val a
  let Q := fun b => q.val b / (r*p.val a)
  have h₁ : ∀ b, 0 ≤ P b := fun b => div_nonneg (p.nn b) hap.le
  have h₂ (b : A) (hb : b ≠ i) : Q b = P b := by
    unfold P Q
    rw [hs b hb,mul_div_mul_left _ _ hr.ne']
  have hz : P i ≤ Q i := by
    unfold P Q
    rw [div_le_div_iff₀ hap ht,he]
    linarith only [mul_le_mul_of_nonneg_right hu hap.le]
  have hq := incumbent_overturn hn h₁ h₂ ha hj haj (div_self hap.ne')
    (r:=p.val a / p.val j) (inv_div _ _).symm ((one_le_div hjp).mpr hja)
    ((one_le_div hap).mpr hai) hz
  rw [overturn_scaled p _ hap,overturn_scaled q _ ht,overturn_scaled p _ hap,
    overturn_scaled q _ ht,mul_mul_mul_comm,mul_mul_mul_comm ((p.val a)^n) (overturn _ _ _ _)]
  exact mul_le_mul_of_nonneg_left hq (mul_nonneg (pow_nonneg hap.le _) (pow_nonneg ht.le _))

end Votes.Caps
#print axioms Votes.Caps.incumbent

