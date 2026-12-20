import VoteBinary
open Finset Function
noncomputable section
namespace Votes
namespace Binary
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}
variable {a b : A}


theorem on_line (hm : Fintype.card A = 2) (h : a ≠ b) (z : ℝ) :
    lead a z a = (1+z)/2 ∧ lead a z b = (1-z)/2 := by
  simp [lead,pure,half hm,h];constructor <;> ring

theorem line_mass (hm : Fintype.card A = 2) (h : a ≠ b) (z : ℝ) (x : Sample A n) :
    mass (lead a z) x = ((1+z)/2)^count x a * ((1-z)/2)^count x b := by
  rw [mass_counts,pair_product hm h,(on_line hm h z).1,(on_line hm h z).2]

theorem near_power (i j : ℕ) (h : i = j ∨ i+1 = j ∨ j+1 = i) (z : ℝ) :
    ((1+z)/2)^i * ((1-z)/2)^j + ((1+z)/2)^j * ((1-z)/2)^i =
      2 * (1-z^2)^((i+j)/2) * ((1+(0:ℝ))/2)^i * ((1-(0:ℝ))/2)^j := by
  have hp (k : ℕ) : ((1+z)/2)^k * ((1-z)/2)^k =
      (1-z^2)^k * (1/2)^k * (1/2)^k := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    congr 1
    ring
  rcases h with e|e|e
  · subst j
    rw [show (i+i)/2=i by omega,hp];ring
  · subst j
    rw [show (i+(i+1))/2=i by omega,pow_succ,pow_succ,pow_succ]
    rw [show ((1+z)/2)^i * (((1-z)/2)^i * ((1-z)/2)) +
          ((1+z)/2)^i * ((1+z)/2) * ((1-z)/2)^i =
          ((1+z)/2)^i * ((1-z)/2)^i by ring,hp]
    ring
  · subst i
    rw [show (j+1+j)/2=j by omega,pow_succ,pow_succ,pow_succ]
    rw [show ((1+z)/2)^j * ((1+z)/2) * ((1-z)/2)^j +
          ((1+z)/2)^j * (((1-z)/2)^j * ((1-z)/2)) =
          ((1+z)/2)^j * ((1-z)/2)^j by ring,hp]
    ring

variable [Nonempty A]

theorem flank_pair (hm : Fintype.card A = 2) (h : a ≠ b) (z : ℝ) (x : Sample A n) :
    mass (lead a z) x * swing a b x +
      mass (lead a z) (label (Equiv.swap a b) x) * swing a b (label (Equiv.swap a b) x) =
      (2*(1-z^2)^(n/2)) * (mass (lead a 0) x * swing a b x) := by
  rw [swing_flip hm h,← add_mul,← mul_assoc]
  by_cases hs : count x a = count x b ∨ count x a+1=count x b ∨ count x b+1=count x a
  · have ha := count_label (Equiv.swap a b) x a
    have hb := count_label (Equiv.swap a b) x b
    rw [Equiv.swap_apply_left] at ha
    rw [Equiv.swap_apply_right] at hb
    rw [line_mass hm h,line_mass hm h,line_mass hm h,ha,hb,near_power _ _ hs,
      pair_counts hm h]
    ring
  rw [swing_formula hm h,if_neg (fun ht => hs (Or.inl ht)),if_neg (fun ht => hs (Or.inr ht))]
  ring

def influence (a b : A) (n : ℕ) (z : ℝ) :=
  ∑ x : Sample A n, mass (lead a z) x * swing a b x

theorem influence_eq (hm : Fintype.card A = 2) (h : a ≠ b) (z : ℝ) (n : ℕ) :
    influence a b n z = (1-z^2)^(n/2) * influence a b n 0 := by
  have ht := sum_congr (s₁:=univ) rfl fun (x : Sample A n) _ => flank_pair hm h z x
  have he := Equiv.sum_comp (label (n:=n) (Equiv.swap a b))
    (fun x => mass (lead a z) x * swing a b x)
  rw [sum_add_distrib,he,← mul_sum] at ht
  unfold influence
  linarith only [ht]

end Binary
end Votes
#print axioms Votes.Binary.influence_eq
