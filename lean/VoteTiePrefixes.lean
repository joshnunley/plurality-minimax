import VoteTiePrize

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

theorem all_tie_words (hn : 0 < n) (hab : a ≠ b) (e : A) :
    ∑ x : Sample A n, tieWord a b e x = 0 := by
  have h := tie_average (p:=uniform A) (e:=e) (b:=b) (fun _ _ => rfl) a n
  have hu (x : Sample A n) : mass (uniform A).val x = (u A)^n := by
    simp [mass,uniform]
  rw [ordinary_uniform hn hab] at h
  change _ = _ * (u A - u A) at h
  simp only [mean,hu,←mul_sum,sub_self,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (u_pos _).ne')

theorem high_words (heb : e ≠ b) (a : A) (x : Sample A n)
    (h : n < 2 * count x e) : tieWord a b e x ≤ 0 := by
  have hz : (plurality x).val b = 0 := by
    by_contra hc
    exact (high_count x heb h).not_ge ((count_le x e).trans_eq (plurality_top x b hc).symm)
  have he : count x e ≤ n := (card_filter_le _ _).trans_eq (by simp)
  simp only [tieWord,hz,mul_zero,zero_sub,neg_nonpos,sub_nonneg]
  exact_mod_cast he

theorem prefix_from_prize (hn : 0 < n) (hm : 3 ≤ Fintype.card A)
    (ht : ∀ (e : A) (h : ℕ), 2*h < n →
      0 ≤ ∑ x : Sample A n, if count x e ≤ h then netPrize e x else 0) :
    CountTest A n := by
  intro a b e hab hea heb h _
  by_cases low : 2*h < n
  · have hs : 2 < size A := by unfold size;exact_mod_cast (show 2 < Fintype.card A by omega)
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hs)
    have hh := prize_identity hab hea heb n (fun i => if i ≤ h then 1 else 0)
    simp only [ite_mul,one_mul,zero_mul] at hh
    rw [hh]
    exact ht e h low
  refine (all_tie_words hn hab e).symm.trans_le ?_
  refine sum_le_sum fun x _ => ?_
  split
  · exact le_rfl
  next h₀ => exact high_words heb a x (by omega)

theorem prefix_from_tails (hn : 0 < n) (hm : 3 ≤ Fintype.card A)
    (ht : ∀ (e : A) (h : ℕ), 2*h < n →
      (∑ x : Sample A n, if h < count x e then netPrize e x else 0) ≤ 0) :
    CountTest A n := by
  apply prefix_from_prize hn hm
  intro e h hh
  have hu : ∃ i j : A, i ≠ j ∧ e ≠ i ∧ e ≠ j := by
    have : Nontrivial (others e) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_others];omega)
    obtain ⟨i,j,hij⟩ := exists_pair_ne (others e)
    exact ⟨i,j,fun h' => hij (Subtype.ext h'),i.property.symm,j.property.symm⟩
  obtain ⟨i,j,hij,hi,hj⟩ := hu
  have hs := prize_identity hij hi hj n (fun _ => 1)
  simp only [one_mul,all_tie_words hn hij,mul_zero] at hs
  have he : (∑ x : Sample A n, if count x e ≤ h then netPrize e x else 0) +
      (∑ x : Sample A n, if h < count x e then netPrize e x else 0) = 0 := by
    rw [←sum_add_distrib]
    refine Eq.trans ?_ hs.symm
    refine sum_congr rfl fun x _ => ?_
    split <;> split <;> first | omega | simp
  linarith only [he,ht e h hh]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.all_tie_words
#print axioms Votes.Phase.Sparse.prefix_from_prize
#print axioms Votes.Phase.Sparse.prefix_from_tails

