import VoteCapIndividual

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [DecidableEq A] in
theorem over_average (h : ℕ) (f : Sample A n → ℕ) :
    unifMean (fun x => overCount h (f x)) =
    ((n:ℝ)-↑(h+1))*unifMean (fun x => if h < f x then 1 else 0) -
    unifMean (fun x => if h < f x then ((n:ℝ)-f x) else 0) := by
  have he (x : Sample A n) : overCount h (f x) =
      ((n:ℝ)-↑(h+1))*(if h < f x then 1 else 0) -
      (if h < f x then ((n:ℝ)-f x) else 0) := by
    unfold overCount
    split <;> ring
  simp only [he,unifMean,mul_sub (mass _ _),sum_sub_distrib,
    mul_left_comm (mass _ _) ((n:ℝ)-↑(h+1)),←mul_sum]

theorem average_over_max (e : A) (n h : ℕ) :
    unifMean (fun x : Sample A n => overCount h (peak x)) ≤
      size A * unifMean (fun x : Sample A n => overCount h (count x e)) := by
  have hs (i : A) : unifMean (fun x : Sample A n => overCount h (count x i)) =
      unifMean (fun x : Sample A n => overCount h (count x e)) := by
    let π := Equiv.swap i e
    have hi : π i = e := Equiv.swap_apply_left _ _
    refine Fintype.sum_equiv (label π) _ _ fun x => ?_
    dsimp only
    rw [←hi,count_label]
    rfl
  apply le_trans (avg_le (uniform A) (max_over (A:=A) (n:=n) h))
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  unfold unifMean at hs
  rw [sum_congr rfl (fun i _ => hs i),sum_const,card_univ,nsmul_eq_mul,size]
  exact le_rfl

theorem quadratic_peak_tail (e : A) [Nontrivial (others e)] (hn : 2 ≤ n) {h : ℕ} (hh : h < n) :
    (size A-1)*n*countTail e n h - (n:ℝ)*(size A-1)/size A*countAtom e (n-1) h -
      ((n:ℝ)-↑(h+1))*(size A*(size A-1)/2)*(countTail e n h)^2 ≤
    (n-maxMean (uniform A) n)*peakTail A n h := by
  rw [peakTail,mul_div_cancel₀ _ (coincident_count e hn).ne']
  have he := average_over_max e n h
  rw [over_average,over_average] at he
  have hm := quadratic_maximum e n h
  unfold maximumTail countTail at hm
  have hs := single_tail_moment e hh.le
  unfold countTail at hs ⊢
  linarith only [he,hs,mul_le_mul_of_nonneg_left hm
    (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr (show h+1 ≤ n from hh)))]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.average_over_max
#print axioms Votes.Phase.Sparse.quadratic_peak_tail

