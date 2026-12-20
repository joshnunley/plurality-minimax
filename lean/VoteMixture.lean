import VoteAverage

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} {p : A → ℝ} {k l : ℕ} {x y : ℤ}

theorem box_cont (p : ℝ) (k : ℕ) (i : ℤ) : Continuous (fun t => box p k t i) := by
  simp only [box,lid]
  split_ifs <;> first | exact continuous_const | exact continuous_const.mul continuous_id

theorem ways_cont (p : A → ℝ) (S : List A) (k : ℕ) (x : ℤ) :
    Continuous (fun t => ways p S k t x) := by
  induction S generalizing x with
  | nil => exact continuous_const
  | cons a S ih =>
    change Continuous (fun t => conv (box (p a) k t) (ways p S k t) x)
    simp only [conv_eq (box_support _ _ _)]
    apply continuous_finsetSum
    exact fun i _ => (box_cont _ _ i).mul (ih (x-i))

def tieRow (p : A → ℝ) (S : List A) (k : ℕ) (x : ℤ) : ℝ → ℝ :=
  fun t => t * ways p S k t x

def joinRow (p : A → ℝ) (S : List A) (k : ℕ) (x : ℤ) : ℝ → ℝ :=
  fun t => (1-t) * ways p S k t x

theorem tie_cont (p : A → ℝ) (S : List A) (k : ℕ) (x : ℤ) :
    Continuous (tieRow p S k x) := continuous_id.mul (ways_cont p S k x)

theorem join_cont (p : A → ℝ) (S : List A) (k : ℕ) (x : ℤ) :
    Continuous (joinRow p S k x) := (continuous_const.sub continuous_id).mul (ways_cont p S k x)

theorem tie_nn (hp : ∀ a, 0 ≤ p a) (S : List A) (k : ℕ) (x : ℤ) :
    0 ≤ avg (tieRow p S k x) :=
  avg_nn fun _ ht => mul_nonneg ht.1 ((ways_good hp ht S k).nn x)

theorem join_nn (hp : ∀ a, 0 ≤ p a) (S : List A) (k : ℕ) (x : ℤ) :
    0 ≤ avg (joinRow p S k x) :=
  avg_nn fun _ ht => mul_nonneg (sub_nonneg.mpr ht.2) ((ways_good hp ht S k).nn x)

/-- A comparison with the larger capacity evaluated one ballot down. -/
theorem back_step (hp : ∀ a, 0 ≤ p a) (S : List A) (hkl : k < l)
    (hxy : y < x) {s t : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    tieRow p S k x t * joinRow p S (l+1) (y-1) s ≤
    tieRow p S l y t * joinRow p S (k+1) (x-1) s := by
  have h₁ := (ways_le hp ht hs (show Before k t (l+1) s from Or.inl (by omega)) S).balance
    (ways_good hp ht S k) (ways_good hp hs S (l+1)) (a:=y-1) (b:=x-1) (c:=y) (d:=x)
      (by omega) (by omega) (by omega)
  have h₂ := ways_jump hp ht hs (show Jump t 1 s from Or.inr rfl) hkl.le
    (show y ≤ x-1 by omega) S
  unfold tieRow joinRow
  linarith only [mul_le_mul_of_nonneg_left (h₁.trans h₂)
    (mul_nonneg ht.1 (sub_nonneg.mpr hs.2))]

theorem backward_mix (hp : ∀ a, 0 ≤ p a) (S : List A) (hkl : k < l) (hxy : y < x) :
    avg (tieRow p S k x) * avg (joinRow p S (l+1) (y-1)) ≤
    avg (tieRow p S l y) * avg (joinRow p S (k+1) (x-1)) := by
  apply avg_pair (tie_cont _ _ _ _) (join_cont _ _ _ _) (tie_cont _ _ _ _) (join_cont _ _ _ _)
  intro s hs t ht _
  linarith only [back_step hp S hkl hxy hs ht,back_step hp S hkl hxy ht hs]

end Votes.Caps
#print axioms Votes.Caps.backward_mix

