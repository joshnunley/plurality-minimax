import VoteModel

open Finset Function
noncomputable section
namespace Votes.Caps

/-- A finite two-row minor expansion. The sign condition is needed
only for ordered pairs of distinct indices. -/
theorem ordered_sum {ι : Type} [LinearOrder ι] {s : Finset ι} {f : ι → ι → ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → 0 ≤ f i j + f j i) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i j := by
  have ha (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) : 0 ≤ f i j + f j i := by
    rcases le_total i j with hij|hji
    · exact h i hi j hj hij
    rw [add_comm]
    exact h j hj i hi hji
  have hu := sum_nonneg (s:=s) (fun i hi => sum_nonneg (s:=s) (ha i hi))
  simp only [sum_add_distrib] at hu
  have hb : (∑ i ∈ s, ∑ j ∈ s, f j i) = ∑ i ∈ s, ∑ j ∈ s, f i j := sum_comm
  rw [hb] at hu
  linarith only [hu]

theorem minor {ι : Type} [LinearOrder ι] {s : Finset ι} {a b c d : ι → ℝ}
    (hab : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → a j * b i ≤ a i * b j)
    (hcd : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → c j * d i ≤ c i * d j) :
    (∑ i ∈ s, a i * d i) * (∑ i ∈ s, b i * c i) ≤
    (∑ i ∈ s, a i * c i) * (∑ i ∈ s, b i * d i) := by
  rw [← sub_nonneg]
  simp only [sum_mul, mul_sum, ← sum_sub_distrib]
  apply ordered_sum
  intro i hi j hj hij
  linarith only [mul_nonneg (sub_nonneg.mpr (hab i hi j hj hij))
    (sub_nonneg.mpr (hcd i hi j hj hij))]

abbrev Row := ℤ → ℝ

def Nonneg (f : Row) := ∀ i, 0 ≤ f i

/-- Likelihood-ratio order with all denominators cleared. -/
def Below (f g : Row) := ∀ i j, i ≤ j → f j * g i ≤ f i * g j

def Shape (f : Row) :=
  ∀ a b c d : ℤ, a ≤ b → a ≤ c → a + d = b + c → f a * f d ≤ f b * f c

theorem Below.chain {f g h : Row} (hf : Nonneg f) (hh : Nonneg h)
    (hfg : Below f g) (hgh : Below g h) (hpos : ∀ x, f x ≤ g x) : Below f h := by
  intro i j hij
  rcases (hf j).eq_or_lt with hz|hp
  · rw [← hz,zero_mul]; exact mul_nonneg (hf _) (hh _)
  apply le_of_mul_le_mul_left _ (hp.trans_le (hpos j))
  linarith only [mul_le_mul_of_nonneg_left (hfg i j hij) (hh j),
    mul_le_mul_of_nonneg_left (hgh i j hij) (hf j)]

theorem Shape.step {f : Row} (h : Shape f) {i j d : ℤ} (hij : i ≤ j) (hd : 0 ≤ d) :
    f i * f (j+d) ≤ f (i+d) * f j :=
  h i (i+d) j (j+d) (by omega) hij (by omega)

end Votes.Caps
#print axioms Votes.Caps.minor

