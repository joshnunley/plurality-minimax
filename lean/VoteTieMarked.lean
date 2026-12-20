import VoteTiePrefixes

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

omit [Nontrivial A] in
theorem mark_sum (e : A) (f : (A → ℕ) → ℝ) (n : ℕ) :
    (∑ x : Sample A (n+1), (count x e:ℝ) * f (count x)) =
    (↑(n+1):ℝ) * ∑ y : Sample A n, f (addCount e 1 (count y)) := by
  have h (k : Fin (n+1)) :
      (∑ x : Sample A (n+1), (if x k=e then (1:ℝ) else 0) * f (count x)) =
      ∑ y : Sample A n, f (addCount e 1 (count y)) := by
    rw [←Equiv.sum_comp (Fin.insertNthEquiv (fun _ => A) k) _,Fintype.sum_prod_type]
    have hi (a : A) (y : Sample A n) :
        count (k.insertNth (α:=fun _ => A) a y) = addCount a 1 (count y) :=
      funext (count_insert k a y)
    change (∑ a : A, ∑ y : Sample A n, (if k.insertNth (α:=fun _ => A) a y k=e
      then (1:ℝ) else 0) * f (count (k.insertNth (α:=fun _ => A) a y))) = _
    rw [sum_comm]
    simp [hi,ite_mul]
  simp_rw [cast_count,sum_mul]
  rw [sum_comm]
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

omit [Nontrivial A] in
theorem no_exception (e : A) (f : (A → ℕ) → ℝ) (l : ℕ) :
    (∑ x : Sample A l, if count x e = 0 then f (count x) else 0) =
    ∑ y : Sample (others e) l, f (count (includeOthers e ∘ y)) := by
  symm
  refine Fintype.sum_of_injective (fun y => includeOthers e ∘ y)
    (includeOthers e).injective.comp_left _ _ ?_ ?_
  · intro x hx
    apply if_neg
    intro h
    have hh : ∀ i, x i ≠ e :=
      fun i => filter_eq_empty_iff.mp (card_eq_zero.mp h) (mem_univ i)
    exact hx ⟨fun i => ⟨x i,hh i⟩,rfl⟩
  intro y
  symm
  apply if_pos
  exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ => (y i).property)

omit [Nontrivial A] in
theorem slice_sum (e : A) (s l : ℕ) (f : (A → ℕ) → ℝ) :
    (∑ x : Sample A (l+s), if count x e = s then f (count x) else 0) =
    ((l+s).choose s:ℝ) *
      ∑ y : Sample (others e) l, f (addCount e s (count (includeOthers e ∘ y))) := by
  induction s generalizing f with
  | zero =>
    have he (c : A → ℕ) : addCount e 0 c = c := by funext j;simp [addCount]
    simp only [Nat.add_zero,no_exception,he,Nat.choose_zero_right,Nat.cast_one,one_mul]
  | succ s ih =>
    let g := fun c : A → ℕ => if c e = s+1 then f c else 0
    have h := mark_sum e g (l+s)
    have hi (c : A → ℕ) :
        g (addCount e 1 c) = if c e = s then f (addCount e 1 c) else 0 := by
      simp only [g,addCount,if_true,add_comm 1,Nat.add_right_cancel_iff]
    have hj (x : Sample A (l+s+1)) :
        (count x e:ℝ) * g (count x) =
        (↑(s+1):ℝ) * (if count x e = s+1 then f (count x) else 0) := by
      unfold g
      split
      · next hh => rw [hh]
      simp
    simp_rw [hi,hj] at h
    rw [←mul_sum,ih (fun c => f (addCount e 1 c)),←mul_assoc,←Nat.cast_mul,
      Nat.add_one_mul_choose_eq,Nat.cast_mul,mul_comm _ (↑(s+1):ℝ),mul_assoc] at h
    simp_rw [addCount_succ] at h
    exact mul_left_cancel₀ (by positivity : (↑(s+1):ℝ) ≠ 0) h

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.mark_sum
#print axioms Votes.Phase.Sparse.no_exception
#print axioms Votes.Phase.Sparse.slice_sum

