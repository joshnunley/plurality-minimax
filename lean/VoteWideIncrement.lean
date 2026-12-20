import VoteWideFlow

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem pair_increment (ha : Leads p a) (hn : 2 ≤ n)
    (hs : (n:ℝ)^2 * p.val a ≤ 1) (b : A) :
    ((n:ℝ)-1)/2 * (p.val a*p.val b*(p.val a-p.val b)) ≤
      p.val a * pivot p n a b - p.val b * pivot p n b a := by
  by_cases h : b = a
  · simp [h]
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1+1 := ⟨n-2,by omega⟩
  let f : (A → ℕ) → ℝ := fun u => 2 - (univ.sup u:ℕ)
  have hc : 1/2 ≤ avg p (fun x : Sample A m => f (count (addVote a (addVote b x)))) := by
    have he : avg p (fun x : Sample A m => f (count (addVote a (addVote b x)))) =
        2 - avg p (fun x : Sample A m => (peak (addVote a (addVote b x)):ℝ)) := by
      simp only [avg,f,peak,mul_sub,sum_sub_distrib,←sum_mul,sum_mass _ p.total,one_mul]
    rw [he]
    rw [show (↑(m+1+1):ℝ) = (m:ℝ)+2 by push_cast;ring] at hs
    linarith only [peak_two ha h m,hs]
  have hx := flow_avg p h (ha b) (m+1+1)
  change (p.val a-p.val b)*avg p (fun x : Sample A (m+1+1) =>
    (count x a:ℝ)*((count x b:ℝ)*f (count x))) ≤ _ at hx
  rw [marked_pair p h f m] at hx
  apply le_of_mul_le_mul_left _ (show 0 < (↑(m+1+1):ℝ) by positivity)
  refine le_trans ?_ hx
  rw [show (↑(m+1+1):ℝ) = (m:ℝ)+2 by push_cast;ring]
  have hz : 0 ≤ (p.val a-p.val b)*(((m:ℝ)+2)*(m+1)*p.val a*p.val b) :=
    mul_nonneg (sub_nonneg.mpr (ha b)) (by have := p.nn a; have := p.nn b; positivity)
  linarith only [mul_le_mul_of_nonneg_left hc hz]

theorem last_ballot (p : Dist A) (a : A) (n : ℕ) :
    law (P A (n+1)) p.val a - law (P A n) p.val a =
    ∑ b, (p.val a*pivot p n a b - p.val b*pivot p n b a) := by
  have h : law (P A (n+1)) p.val a = ∑ b, p.val b * added p n b a :=
    avg_head p (fun x : Sample A (n+1) => (plurality x).val a)
  rw [h,sum_sub_distrib,←mul_sum,pivot_total,mul_zero]
  simp only [pivot,P,mul_sub,sum_sub_distrib,←sum_mul,p.total,one_mul]
  ring

theorem law_rises (ha : Leads p a) (n : ℕ) :
    law (P A n) p.val a ≤ law (P A (n+1)) p.val a := by
  rw [←sub_nonneg,last_ballot]
  exact sum_nonneg fun b _ => sub_nonneg.mpr (flow p (ha b))

theorem extra (ha : Leads p a) (hn : 2 ≤ n) (hs : (n:ℝ)^2 * p.val a ≤ 1) :
    ((n:ℝ)-1)/2 * (p.val a*(p.val a-squares p)) ≤
    law (P A (n+1)) p.val a - law (P A n) p.val a := by
  rw [last_ballot]
  refine le_trans (le_of_eq ?_) (sum_le_sum (s:=univ) fun b _ => pair_increment ha hn hs b)
  have he (b : A) : p.val a * p.val b * (p.val a-p.val b) =
      p.val a * (p.val a * p.val b - p.val b^2) := by ring
  simp only [he,←mul_sum,sum_sub_distrib,p.total,mul_one,squares]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.pair_increment
#print axioms Votes.Phase.Sparse.extra

