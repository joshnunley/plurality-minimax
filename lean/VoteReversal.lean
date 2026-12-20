import VoteRowLaw
import VoteCutoff

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {i j : A} {n : ℕ}

def overturn (p : A → ℝ) (n : ℕ) (j i : A) :=
  ∑ x : Sample A n, mass p x * harm x j i

theorem poly_pivot (p : Dist A) (n : ℕ) (j i : A) :
    pivot p n j i = overturn p.val n j i := by
  simp only [pivot,overturn,law,added,harm,mul_sub,sum_sub_distrib]

theorem overturn_eq {p q : A → ℝ} (ho : ∀ a ∈ rest i j, p a = q a)
    (hj : j ≠ i) (n : ℕ) :
    overturn p n j i = (n.factorial:ℝ) * event q (rest i j).toList n (p i) (p j) := by
  unfold overturn event H J
  simp_rw [harm_split _ hj,mul_add,mul_sum,sum_add_distrib]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun r _ => tie_mass ho hj n r
  rw [sum_comm]
  exact sum_congr rfl fun r _ => join_mass ho hj n r

theorem overturn_scaled (p : Dist A) (r : ℝ) (hr : 0 < r) (n : ℕ) (j i : A) :
    pivot p n j i = r^n * overturn (fun a => p.val a / r) n j i := by
  rw [poly_pivot,overturn,overturn,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [←mul_assoc,mass,mass,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')]

/-- Raising the weight of i increases the ratio of the pivot with
incumbent i to the reverse pivot. No assumption is made on the other
shares, including whether they all vanish. -/
theorem reversal {p q : Dist A} (h : Phase.Raise p q i) (hj : j ≠ i)
    (hp : 0 < p.val j) :
    pivot p n j i * pivot q n i j ≤ pivot p n i j * pivot q n j i := by
  obtain ⟨r,hr,hu,he,hs⟩ := h
  let z : A → ℝ := fun a => q.val a / r
  have hi : p.val i ≤ z i := by
    unfold z
    rw [le_div_iff₀ hr,he];linarith
  have hz (a : A) (ha : a ≠ i) : z a = p.val a := by
    unfold z
    rw [hs a ha,mul_div_cancel_left₀ _ hr.ne']
  have hv : ∀ a ∈ rest i j, z a = p.val a :=
    fun a ha => hz a (rest_iff.mp ha).2
  have hv' : ∀ a ∈ rest j i, z a = p.val a :=
    fun a ha => hz a (rest_iff.mp ha).1
  have hq (a b : A) : pivot q n a b = r^n * overturn z n a b :=
    overturn_scaled q r hr n a b
  rw [poly_pivot p n j i,poly_pivot p n i j,hq,hq,
    overturn_eq (p:=p.val) (q:=p.val) (fun _ _ => rfl) hj,
    overturn_eq (p:=p.val) (q:=p.val) (fun _ _ => rfl) hj.symm,
    overturn_eq hv hj,overturn_eq hv' hj.symm,hz j hj,rest_comm j i]
  have hx := event_order p.nn (rest i j).toList n (p.nn i) hp hi
  linarith only [mul_le_mul_of_nonneg_left hx
    (mul_nonneg (pow_nonneg hr.le n) (sq_nonneg (n.factorial:ℝ)))]

end Votes.Caps
#print axioms Votes.Caps.overturn_eq
#print axioms Votes.Caps.reversal

