import VoteThreeQuarters

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

theorem pair_linear (ha : Leads p a) (hn : 2 ≤ n)
    (b : A) :
    ((n:ℝ)-1)*(1 - ((n:ℝ)-2)*((n:ℝ)+1)/2*p.val a) * (p.val a*p.val b*(p.val a-p.val b)) ≤
      p.val a * pivot p n a b - p.val b * pivot p n b a := by
  by_cases h : b = a
  · simp [h]
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1+1 := ⟨n-2,by omega⟩
  let f : (A → ℕ) → ℝ := fun u => 2 - (univ.sup u:ℕ)
  have hc : 1 - (m:ℝ)*((m:ℝ)+3)/2*p.val a ≤ avg p (fun x : Sample A m => f (count (addVote a (addVote b x)))) := by
    have he : avg p (fun x : Sample A m => f (count (addVote a (addVote b x)))) =
        2 - avg p (fun x : Sample A m => (peak (addVote a (addVote b x)):ℝ)) := by
      simp only [avg,f,peak,mul_sub,sum_sub_distrib,←sum_mul,sum_mass _ p.total,one_mul]
    rw [he]
    linarith only [peak_marked ha h m]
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

theorem extra_linear (ha : Leads p a) (hn : 2 ≤ n) :
    ((n:ℝ)-1)*(1-((n:ℝ)-2)*((n:ℝ)+1)/2*p.val a) * (p.val a*(p.val a-squares p)) ≤
    law (P A (n+1)) p.val a - law (P A n) p.val a := by
  rw [last_ballot]
  refine le_trans (le_of_eq ?_) (sum_le_sum (s:=univ) fun b _ => pair_linear ha hn b)
  have he (b : A) : p.val a * p.val b * (p.val a-p.val b) =
      p.val a * (p.val a * p.val b - p.val b^2) := by ring
  simp only [he,←mul_sum,sum_sub_distrib,p.total,mul_one,squares]

def estimate (m a : ℝ) :=
  m*(m-1)*a/2 - ((m*(m-1)*a)^2/8 + m*(m-1)*(2*m-7)*a^2/12)

theorem raise_linear (ha : Leads p a) (hn : 1 ≤ n) :
    p.val a + estimate n (p.val a)*(p.val a-squares p) ≤
      law (P A (n+1)) p.val a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n
      simpa [estimate,P,one_law] using law_rises ha 1
    have hn' : 1 ≤ n := by omega
    have h := extra_linear ha (show 2 ≤ n+1 by omega)
    rw [Nat.cast_succ] at h ⊢
    have h₀ := ih hn'
    unfold estimate at h₀ ⊢
    linarith only [h,h₀]

theorem linear_price (ha : Leads p a) (hd : 0 ≤ d)
    (he : bench A d < risk (P A n) p.val d a)
    (hm : 1 ≤ m) (hu : m+1 ≤ n) :
    d * (1+estimate m (p.val a)) < 1 := by
  have h₁ := (raise_linear ha hm).trans (raise_to ha hu)
  have h₂ := upper_welfare ha (show 0 < n by omega)
  have h₃ := mul_le_mul_of_nonneg_left (spread_nonneg p) hd
  rw [risk] at he
  rw [bench] at he
  by_contra! h
  have h₄ := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (squares_le ha))
  linarith only [he,h₂,h₃,h₄,mul_le_mul_of_nonneg_left h₁ hd]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.raise_linear
#print axioms Votes.Phase.Sparse.linear_price

