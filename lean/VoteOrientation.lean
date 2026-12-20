import VoteOdds
import VoteTableCore

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

variable {l t : ℕ}

/-- A sufficient comparison of ordinary and forced win probabilities.
It only concerns the distribution at the tie. -/
def Orientation (p : Dist A) (a b : A) (l t : ℕ) :=
  ∀ j, a ≠ j → chance p a l t j * chance p a l 0 b ≤
    chance p a l 0 j * chance p a l t b

theorem odds_of_orientation (hp : Profile p a b) (ho : Orientation p a b l t) :
    Odds p a b l t := by
  have he (v : ℕ) : ∑ j ∈ univ.erase a, chance p a l v j = 1 - chance p a l v a := by
    rw [eq_sub_iff_add_eq,sum_erase_add _ _ (mem_univ _),total_chance]
  have h := sum_le_sum (s:=univ.erase a) (fun j hj => ho j (mem_erase.mp hj).1.symm)
  rw [←sum_mul,←sum_mul,he,he] at h
  have h₀ := compare_zero hp l
  rw [compareAt] at h₀
  rw [Odds,compareAt]
  linarith only [h,congrArg (fun u : ℝ => u * chance p a l t b) h₀]

def Tied (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (l : ℕ) :=
  ∀ (p : Dist A) (a b : A), Profile p a b →
    1 ≤ cutoff A l * change (P A l) p (move b a) b

def Directed (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (l t : ℕ) :=
  ∀ (p : Dist A) (a b : A), Profile p a b → Orientation p a b l t

theorem cutoff_from_orientation (hn : 9 ≤ n)
    (ht : 3 ≤ Fintype.card A → 9 ≤ n → ∀ l, 5 ≤ l → l ≤ n → Tied A l)
    (ho : 3 ≤ Fintype.card A → 9 ≤ n → ∀ l t, n = l+t → 0 < t → t ≤ l →
      Directed A l t) : Conclusion A n := by
  apply cutoff_from_reduced (by omega)
  intro hm _ p a b hp
  have hn' : 9 ≤ n := by omega
  exact reduced_from_odds hp hn' (fun l hk hu => ht hm hn' l hk hu p a b hp)
    (fun l t he hh hu => odds_of_orientation hp (ho hm hn' l t he hh hu p a b hp))

end Votes.Phase.Force
#print axioms Votes.Phase.Force.odds_of_orientation
#print axioms Votes.Phase.Force.cutoff_from_orientation

