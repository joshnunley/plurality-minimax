import VotePairPay
import VoteColumnSum
import VotePhase
open Finset Function
noncomputable section
namespace Votes.Phase
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}

open Votes.Small

theorem flatten_gain (hn : 0 < n) : LocalSign A n := by
  apply local_test
  intro p s i a hp hi ha hb hia hmin hmax
  have hne : i ≠ a := fun e => hia.ne (congrArg p.val e)
  apply nonneg_of_mul_nonneg_right _ hb
  rw [←columns_sum hn hp hi hne,←sum_erase_add _ _ hi,
    ←sum_erase_add _ _ (mem_erase.mpr ⟨hne.symm,ha⟩ : a ∈ s.erase i),add_assoc,←sum_add_distrib]
  refine add_nonneg (sum_nonneg fun j hj => ?_) (sum_nonneg fun x _ => double_front p hne hia.le x)
  obtain ⟨hja,hj'⟩ := mem_erase.mp hj
  obtain ⟨hji,hjs⟩ := mem_erase.mp hj'
  exact all_pairs p hne hji hja.symm (hmin _ hjs) (hmax j)

/-- Uniform bound on every positive face, normalized by the size and
cutoff of the whole field. No pivot comparison or numerical certificate. -/
theorem minimum (hn : 0 < n) :
    MinimumBound (P A (n+1)) (cutoff A (n+1) / (size A - 1)) :=
  from_local_sign (flatten_gain hn)

theorem two_tests (hn : 0 < n) (ratios : Ratios A n)
    (leading : TopPair (P A (n+1)) (cutoff A (n+1))) :
    Conclusion A (n+1) :=
  decision (Nat.succ_pos _) (middle hn ratios) (minimum hn) leading

end Votes.Phase
#print axioms Votes.Phase.flatten_gain
#print axioms Votes.Phase.minimum
#print axioms Votes.Phase.two_tests
