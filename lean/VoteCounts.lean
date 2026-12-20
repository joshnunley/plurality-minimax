import VoteModel

open Finset Function
noncomputable section
namespace Votes
variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

def count (x : Sample A n) (i : A) : ℕ := #{k | x k = i}

omit [Fintype A] in
theorem cast_count (x : Sample A n) (i : A) :
    (count x i : ℝ) = ∑ k, if x k = i then 1 else 0 := by
  rw [sum_boole]; rfl

theorem count_total (x : Sample A n) : ∑ i, (count x i : ℝ) = n := by
  simp_rw [cast_count]
  rw [sum_comm]
  simp

def peak (x : Sample A n) := univ.sup (count x)

theorem count_le (x : Sample A n) (i : A) : count x i ≤ peak x :=
  le_sup (mem_univ i)

def winners (x : Sample A n) : Finset A := {i | count x i = peak x}

theorem has_winner [Nonempty A] (x : Sample A n) : (winners x).Nonempty := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup univ univ_nonempty (count x)
  exact ⟨i, mem_filter.mpr ⟨hi, he.symm⟩⟩

def top (R : Rule A n) := ∀ x i, (R x).val i ≠ 0 → count x i = peak x

def plurality [Nonempty A] : Rule A n := fun x =>
  { val := fun i => if i ∈ winners x then ((winners x).card : ℝ)⁻¹ else 0
    nn := fun i => by split <;> positivity
    total := by
      have hp : 0 < ((winners x).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (has_winner x))
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hp.ne' }

theorem plurality_top [Nonempty A] : top (plurality (A := A) (n := n)) := by
  intro x i hi
  by_contra h
  simp [plurality, winners, h] at hi

def selected (R : Rule A n) (x : Sample A n) :=
  ∑ i, (R x).val i * (count x i : ℝ)

theorem peak_gap (R : Rule A n) (x : Sample A n) :
    (peak x : ℝ) - selected R x =
    ∑ i, (R x).val i * ((peak x : ℝ) - count x i) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, Dist.total, one_mul, selected]

theorem selected_le (R : Rule A n) (x : Sample A n) : selected R x ≤ peak x := by
  rw [← sub_nonneg, peak_gap]
  exact sum_nonneg fun i _ => mul_nonneg ((R x).nn _)
    (sub_nonneg.mpr (Nat.cast_le.mpr (count_le x i)))

theorem selected_eq_iff (R : Rule A n) (x : Sample A n) :
    selected R x = peak x ↔ ∀ i, (R x).val i ≠ 0 → count x i = peak x := by
  rw [eq_comm, ← sub_eq_zero, peak_gap, sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg ((R x).nn i)
      (sub_nonneg.mpr (Nat.cast_le.mpr (count_le x i))))]
  constructor
  · intro h i hi
    exact Nat.cast_injective (R := ℝ)
      (sub_eq_zero.mp ((mul_eq_zero.mp (h i (mem_univ i))).resolve_left hi)).symm
  · intro h i _
    by_cases hi : (R x).val i = 0
    · rw [hi, zero_mul]
    rw [h i hi, sub_self, mul_zero]

variable [Nonempty A]

def unifMean (f : Sample A n → ℝ) :=
  ∑ x, mass (uniform A).val x * f x

def advantage (R : Rule A n) := unifMean (selected R) - (n : ℝ) * u A
def slope (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :=
  unifMean (fun x : Sample A n => (peak x : ℝ)) - (n : ℝ) * u A

def cutoff (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) :=
  (1 - u A) / slope A n

omit [DecidableEq A] in
theorem unif_pos (x : Sample A n) : 0 < mass (uniform A).val x :=
  prod_pos fun _ _ => u_pos A

theorem advantage_le (R : Rule A n) : advantage R ≤ slope A n := by
  apply sub_le_sub _ le_rfl
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (selected_le R x) (unif_pos x).le

theorem advantage_eq_iff (R : Rule A n) : advantage R = slope A n ↔ top R := by
  unfold advantage slope unifMean
  rw [sub_left_inj]
  constructor
  · intro h x
    apply (selected_eq_iff R x).mp
    by_contra hn
    have hx := lt_of_le_of_ne (selected_le R x) hn
    exact (sum_lt_sum (s := univ)
      (fun y _ => mul_le_mul_of_nonneg_left (selected_le R y) (unif_pos y).le)
      ⟨x, mem_univ x, mul_lt_mul_of_pos_left hx (unif_pos x)⟩).ne h
  · intro h
    exact sum_congr rfl fun x _ => congrArg _ ((selected_eq_iff R x).mpr (h x))

theorem mean_le_peak (x : Sample A n) : (n : ℝ) * u A ≤ peak x := by
  have h := sum_le_sum (s := univ) (fun i _ => Nat.cast_le (α := ℝ) |>.mpr (count_le x i))
  rw [count_total, sum_const, nsmul_eq_mul, card_univ] at h
  calc
    _ ≤ size A * peak x * u A := mul_le_mul_of_nonneg_right h (u_pos A).le
    _ = _ := by rw [mul_right_comm, size_u, one_mul]


section Positive
variable [Nontrivial A]

theorem slope_pos (hn : 0 < n) : 0 < slope A n := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let z : Sample A n := fun _ => a
  have hz : n ≤ peak z := by
    simpa [count, z] using count_le z a
  have hu : (n : ℝ) * u A < peak z := by
    exact lt_of_lt_of_le (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hn) (u_lt_one A))
      (Nat.cast_le.mpr hz)
  apply sub_pos.mpr
  calc
    (n : ℝ) * u A = ∑ x : Sample A n, mass (uniform A).val x * (n * u A) := by
      rw [← sum_mul, sum_mass _ (uniform A).total, one_mul]
    _ < _ := sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (mean_le_peak x) (unif_pos x).le)
      ⟨z, mem_univ z, mul_lt_mul_of_pos_left hu (unif_pos z)⟩

theorem cutoff_pos (hn : 0 < n) : 0 < cutoff A n :=
  div_pos (sub_pos.mpr (u_lt_one A)) (slope_pos hn)

theorem cutoff_formula (hn : 0 < n) :
    cutoff A n = (size A - 1) /
      (size A * unifMean (fun x : Sample A n => (peak x : ℝ)) - n) := by
  have he : size A * slope A n =
      size A * unifMean (fun x : Sample A n => (peak x : ℝ)) - n := by
    unfold slope
    rw [mul_sub, mul_left_comm (size A) (n : ℝ), size_u, mul_one]
  rw [← he, cutoff, div_eq_div_iff (slope_pos hn).ne'
    (mul_pos (size_pos A) (slope_pos hn)).ne']
  rw [← mul_assoc, sub_mul, one_mul, mul_comm (u A), size_u]

end Positive
end Votes

#print axioms Votes.advantage_eq_iff
#print axioms Votes.cutoff_formula
