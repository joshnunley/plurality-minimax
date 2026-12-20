import VoteCollapse

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

variable {l t : ℕ}

def boosted (a : A) (t : ℕ) (x : Sample A l) := election (addCount a t (count x))

def chance (p : Dist A) (a : A) (l t : ℕ) (j : A) :=
  mean p fun x : Sample A l => boosted a t x j

def score (p : Dist A) (a b : A) (l t : ℕ) :=
  mean p fun x : Sample A l => ((count x b:ℝ)-count x a) * boosted a t x b

def compareAt (p : Dist A) (a b : A) (l t : ℕ) :=
  1 - chance p a l t a + chance p a l t b

theorem gain_counts (hne : a ≠ b) (he : p.val a = p.val b) (s : Fin n → Bool) :
    gain p a s b = mean p (fun x =>
    ((count (keep a s x) b:ℝ) - count (keep a s x) a + times s) * (plurality (keep a s x)).val b) := by
  rw [gain_eq he hne]
  apply congrArg (mean p)
  funext x
  by_cases h : (plurality (keep a s x)).val b = 0
  · simp [h]
  rw [plurality_top _ _ h,count_keep]
  simp only [pure,if_true,residual,mul_one]
  ring

theorem block (hp : Profile p a b) (s : Fin n → Bool) :
    ∃ l t : ℕ, n = l+t ∧ times s = (t:ℝ) ∧
      balance p a b s = compareAt p a b l t ∧ gain p a s b = score p a b l t := by
  obtain ⟨l,t,hn,hs,h⟩ := collapse p a s
  have hw (j : A) : win p a s j = chance p a l t j := h fun c => election c j
  refine ⟨l,t,hn,hs,by rw [balance,compareAt,hw,hw],?_⟩
  rw [gain_counts hp.1 hp.2.2.1,hs]
  refine (h fun c => ((c b:ℝ) - c a + t) * election c b).trans ?_
  apply congrArg (mean p)
  funext x
  change _ * boosted a t x b = _
  congr 1
  simp only [addCount,hp.1,if_false,zero_add,if_true,Nat.cast_add]
  ring

theorem boosted_zero (a : A) (x : Sample A l) :
    boosted a 0 x = (plurality x).val := by
  have h : addCount a 0 (count x) = count x := by funext i; simp [addCount]
  rw [boosted,h]
  rfl

theorem score_zero (p : Dist A) (a b : A) (l : ℕ) :
    score p a b l 0 = gain p a (fun _ : Fin l => false) b := by
  simp only [score,boosted_zero]
  rfl

theorem compare_zero (hp : Profile p a b) (l : ℕ) :
    compareAt p a b l 0 = 1 := by
  have h : law (P A l) p.val a = law (P A l) p.val b :=
    (win_mono p hp.2.2.1.le).antisymm (win_mono p hp.2.2.1.ge)
  simp only [compareAt,chance,boosted_zero]
  change 1 - law (P A l) p.val a + law (P A l) p.val b = _
  rw [h,sub_add_cancel]

end Votes.Phase.Force
#print axioms Votes.Phase.Force.block
#print axioms Votes.Phase.Force.compare_zero

