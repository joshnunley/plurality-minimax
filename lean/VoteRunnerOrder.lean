import VoteRunnerInsert

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

section
variable {U : Type} [Fintype U]

theorem rank_average (f g r : U → ℝ)
    (h : ∀ i j, r i < r j → f j * g i ≤ f i * g j) :
    (∑ i, f i * r i) * (∑ i, g i) ≤ (∑ i, g i * r i) * (∑ i, f i) := by
  let F := fun i j => (f i * r i) * g j - (g i * r i) * f j
  have hs (i j : U) : F i j + F j i ≤ 0 := by
    have hh : 0 ≤ (r j - r i) * (f i * g j - f j * g i) := by
      rcases lt_trichotomy (r i) (r j) with hl|he|hl
      · exact mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr (h i j hl))
      · rw [he,sub_self,zero_mul]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl.le) (sub_nonpos.mpr (h j i hl))
    unfold F
    linarith only [hh]
  have hu : (∑ i, ∑ j, (F i j + F j i)) ≤ 0 :=
    sum_nonpos fun i _ => sum_nonpos fun j _ => hs i j
  simp only [sum_add_distrib,F,sum_sub_distrib,←mul_sum,←sum_mul] at hu
  linarith only [hu]
end

omit [Nontrivial A] [DecidableEq A] in
theorem count_drops (k : Fin (l+1)) (f : Sample A l → ℝ) :
    (∑ x : Sample A (l+1), f (dropOne k x)) = size A * ∑ y, f y := by
  rw [←Equiv.sum_comp (Fin.insertNthEquiv (fun _ => A) k) _,Fintype.sum_prod_type]
  change (∑ a : A, ∑ y : Sample A l, f (dropOne k (k.insertNth (α:=fun _ => A) a y))) = _
  simp only [drop_insert,sum_const,card_univ,nsmul_eq_mul,size]

def extraMass (e : A) (s l : ℕ) :=
  ∑ y : Sample (others e) l, winExtra e s y

def extraPeak (e : A) (s l : ℕ) :=
  ∑ y : Sample (others e) l, winExtra e s y * (peak y:ℝ)

omit [Nontrivial A] in
theorem drop_order (e : A) [Nonempty (others e)] (s : ℕ) (k : Fin (l+1)) :
    (∑ x : Sample (others e) (l+1), winExtra e s x * (peak (dropOne k x):ℝ)) *
        extraMass e (s+1) l ≤
      extraPeak e (s+1) l * extraMass e s (l+1) := by
  have h := rank_average (fun x : Sample (others e) (l+1) => winExtra e s x)
    (fun x => winExtra e (s+1) (dropOne k x)) (fun x => (peak (dropOne k x):ℝ))
    (fun x y hh => extra_cross e s k x y (Nat.cast_lt.mp hh))
  rw [count_drops k (winExtra e (s+1)),
    count_drops k (fun y => winExtra e (s+1) y * (peak y:ℝ))] at h
  rw [mul_left_comm, mul_assoc (size (others e))] at h
  exact le_of_mul_le_mul_left h (size_pos _)

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.rank_average
#print axioms Votes.Phase.Sparse.drop_order

