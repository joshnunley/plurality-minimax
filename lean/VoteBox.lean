import VoteConvolve

open Finset Function
noncomputable section
namespace Votes.Caps

/-- A single exponential generating function coefficient with zero extension. -/
def atom (p : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then p ^ n.toNat / (n.toNat.factorial : ℝ) else 0

def lid (k : ℕ) (t : ℝ) (n : ℤ) : ℝ :=
  if n < (k : ℤ) then 1 else if n = k then t else 0

def box (p : ℝ) (k : ℕ) (t : ℝ) : Row := fun n => atom p n * lid k t n

variable {p t s : ℝ} {k l : ℕ}

theorem atom_nn (hp : 0 ≤ p) : Nonneg (atom p) := by
  intro n
  rw [atom]
  split <;> positivity

@[simp] theorem atom_nat (p : ℝ) (n : ℕ) :
    atom p n = p ^ n / (n.factorial : ℝ) := by simp [atom]

theorem atom_step (p : ℝ) (i : ℤ) (hi : 0 ≤ i) :
    (i+1 : ℝ) * atom p (i+1) = p * atom p i := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
  rw [← Nat.cast_succ,atom_nat,atom_nat,Nat.factorial_succ,pow_succ]
  push_cast
  have h : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  field_simp

theorem atom_shift (hp : 0 ≤ p) (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) (r : ℕ) :
    atom p a * atom p (b+r) ≤ atom p (a+r) * atom p b := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_succ,← add_assoc,← add_assoc]
    have hpos : 0 < (a + r + 1 : ℝ) := by exact_mod_cast (show 0 < a + (r:ℤ) + 1 by omega)
    have hle : (a + r + 1 : ℝ) ≤ (b + r + 1 : ℝ) := by exact_mod_cast (by omega : a+(r:ℤ)+1 ≤ b+r+1)
    have hx := atom_step p (a+r) (by omega)
    have hy := atom_step p (b+r) (by omega)
    push_cast at hx hy
    apply le_of_mul_le_mul_left _ hpos
    linarith only [mul_le_mul_of_nonneg_left ih hp,
      mul_le_mul_of_nonneg_right hle (mul_nonneg (atom_nn hp a) (atom_nn hp (b+r+1))),
      congrArg (fun x => x * atom p b) hx,congrArg (fun x => atom p a * x) hy]

theorem atom_shape (hp : 0 ≤ p) : Shape (atom p) := by
  intro a b c d hab hac he
  by_cases ha : 0 ≤ a
  · have h := atom_shift hp a c ha hac (b-a).toNat
    rwa [show c + ((b-a).toNat:ℤ) = d by omega,show a + ((b-a).toNat:ℤ) = b by omega] at h
  rw [show atom p a = 0 by simp [atom,ha], zero_mul]
  exact mul_nonneg (atom_nn hp _) (atom_nn hp _)

theorem lid_nn (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) : Nonneg (lid k t) := by
  intro n
  simp only [lid]
  split_ifs <;> first | exact ht.1 | norm_num

theorem lid_shape (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) : Shape (lid k t) := by
  intro a b c d hab hac he
  rcases hab.eq_or_lt with h|h
  · subst b;rw [show d=c by omega]
  rcases hac.eq_or_lt with h'|h'
  · subst c;rw [show d=b by omega,mul_comm]
  by_cases hd : d ≤ k
  · have h1 : lid k t d ≤ 1 := by
      unfold lid
      split_ifs <;> first | exact ht.2 | norm_num
    rw [show lid k t a = 1 by simp [lid,show a < (k:ℤ) by omega],
        show lid k t b = 1 by simp [lid,show b < (k:ℤ) by omega],
        show lid k t c = 1 by simp [lid,show c < (k:ℤ) by omega],one_mul,one_mul]
    exact h1
  rw [show lid k t d = 0 by simp [lid,show ¬d < (k:ℤ) by omega,show d ≠ k by omega],mul_zero]
  exact mul_nonneg (lid_nn ht k _) (lid_nn ht k _)

theorem box_nn (hp : 0 ≤ p) (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    Nonneg (box p k t) :=
  fun n => mul_nonneg (atom_nn hp n) (lid_nn ht k n)

theorem box_short (p : ℝ) (k : ℕ) (t : ℝ) : Short (box p k t) := by
  refine ⟨Icc 0 (k:ℤ),?_⟩
  intro i hi
  simp only [box,atom,lid] at hi
  rw [mem_Icc]
  split_ifs at hi <;> first | omega | simp at hi

theorem box_shape (hp : 0 ≤ p) (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    Shape (box p k t) := by
  intro a b c d hab hac he
  simp only [box]
  linarith only [mul_le_mul (atom_shape hp a b c d hab hac he) (lid_shape ht k a b c d hab hac he)
    (mul_nonneg (lid_nn ht k _) (lid_nn ht k _))
    (mul_nonneg (atom_nn hp _) (atom_nn hp _))]

end Votes.Caps
#print axioms Votes.Caps.box_shape

