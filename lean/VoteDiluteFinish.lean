import VoteDiluteIntegral

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}


theorem adjacent_sparse (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hn : 10 ≤ n) (hm : 4*n ≤ Fintype.card A) :
    Adjacent A n := by
  intro e inst
  rw [adjacent_iff_gain e (by omega)]
  have hp : 0 ≤ maxMean (uniform A) n :=
    sum_nonneg fun _ _ => mul_nonneg (mass_nn _ _) (Nat.cast_nonneg _)
  refine le_trans (sub_le_self _ hp) ?_
  cases n with
  | zero => omega
  | succ n =>
    have hh : (4:ℝ)*n ≤ size A := by
      unfold size
      exact_mod_cast (show 4*n ≤ Fintype.card A by omega)
    have hu := (mul_le_mul_of_nonneg_right hh (u_pos A).le).trans_eq (size_u A)
    exact dilution_gain e (by omega) (by omega) (by linarith only [hu])

theorem sparse_field_tests (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hn : 83 ≤ n) (hm : 4*n < Fintype.card A) :
    FieldTests A n := by
  apply wide_field_tests (by omega) hn (adjacent_sparse A (by omega) hm.le)
  rw [wideParameter,if_neg (by omega),if_neg hm.not_ge]
  exact margin_sparse A (by omega) hm.le

theorem tests_give_counts (hn : 2 ≤ n) (hm : 3 ≤ Fintype.card A)
    (hf : FieldTests A n) : CountTest A n := by
  obtain ⟨hd,α,hr,hα,hv⟩ := hf
  apply count_region (by omega) hm hd
  intro e h hl hh
  have : Nontrivial (others e) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_others];omega)
  rcases hv e h hl hh with hx|hx
  · exact compare_suffices e hn (by omega)
      (tail_from_tests e hn (by omega) hl hr hα hx)
  exact far_tail e hl hx

theorem sparse_field_counts (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A]
    (hn : 83 ≤ n) (hm : 4*n < Fintype.card A) :
    CountTest A n := tests_give_counts (by omega) (by omega) (sparse_field_tests A hn hm)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.adjacent_sparse
#print axioms Votes.Phase.Sparse.sparse_field_tests
#print axioms Votes.Phase.Sparse.sparse_field_counts

