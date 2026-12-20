import VoteTieWord

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

def CountTest (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ (a b e : A), a ≠ b → e ≠ a → e ≠ b → ∀ h : ℕ, h ≤ n →
    0 ≤ ∑ x : Sample A n, if count x e ≤ h then tieWord a b e x else 0

theorem weak_from_counts (hn : 0 < n) (ht : CountTest A n) : OneWeak A n := by
  intro p a b e hp hea heb hj
  let z := p.val e / p.val b
  have hz : 0 ≤ z := div_nonneg (p.nn _) hp.2.1.le
  have hu : z ≤ 1 := (div_le_one hp.2.1).mpr (hp.2.2.2.1 e)
  have hf : Fits p univ b e z := by
    intro i
    by_cases h : i=e
    · subst i
      simp [mask,bonusIndex,z,mul_div_cancel₀ _ hp.2.1.ne']
    simp [mask,bonusIndex,h,hj i h]
  have he (x : Sample A n) : mass p.val x = p.val b ^ n * z ^ count x e := by
    rw [sample_tilt hf]
    simp [mask,mass]
  have h := prefix_sum (fun x : Sample A n => tieWord a b e x) (fun x => count x e)
    hz hu (m:=n) (fun x => (card_filter_le _ _).trans_eq (by simp)) (ht a b e hp.1 hea heb)
  have hh : 0 ≤ mean p (fun x : Sample A n => tieWord a b e x) := by
    unfold mean
    simp only [he,mul_assoc,←mul_sum]
    exact mul_nonneg (pow_nonneg hp.2.1.le _) h
  rw [tie_average hj] at hh
  have h' : (1:ℝ) < size A := by
    unfold size
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial A)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh
    (mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr h')))

theorem cutoff_from_counts (hn : 92 ≤ n)
    (ht : ∀ l t : ℕ, n=l+t → t^2 < l →
      ∀ (B : Type) [Fintype B] [DecidableEq B] [Nontrivial B],
        3 ≤ Fintype.card B → Fintype.card B ≤ Fintype.card A → CountTest B l) :
    Conclusion A n := by
  apply cutoff_from_weak hn
  intro l t he hs B _ _ _ hl hu
  exact weak_from_counts (by omega) (ht l t he hs B hl hu)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.weak_from_counts
#print axioms Votes.Phase.Sparse.cutoff_from_counts

