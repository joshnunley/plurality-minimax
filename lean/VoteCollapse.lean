import VoteSubsample

open Finset Function
noncomputable section
namespace Votes.Phase.Force
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}
variable {s : Fin n → Bool} {r d : ℝ}

variable {l t : ℕ}

def addCount (a : A) (t : ℕ) (c : A → ℕ) (j : A) := (if a=j then t else 0) + c j

def election (u : A → ℕ) : A → ℝ :=
  let W := univ.filter (fun i => u i = univ.sup u)
  fun j => if j ∈ W then (W.card:ℝ)⁻¹ else 0

omit [Nontrivial A] [Fintype A] in
theorem addCount_succ (a : A) (t : ℕ) (c : A → ℕ) :
    addCount a 1 (addCount a t c) = addCount a (t+1) c := by
  funext j
  by_cases h : a = j <;> simp [addCount,h]
  omega

omit [Nontrivial A] [Fintype A] in
theorem remove_hit {s : Fin (n+1) → Bool} {k : Fin (n+1)} (hk : s k = true)
    (a : A) (x : Sample A (n+1)) :
    count (keep a s x) = addCount a 1
      (count (keep a (dropOne k s) (dropOne k x))) := by
  funext j
  rw [drop_count k,addCount]
  have he : keep a s x k = a := by simp [keep,hk]
  rw [he]
  rfl

theorem times_hit {s : Fin (n+1) → Bool} {k : Fin (n+1)} (hk : s k = true) :
    times s = 1 + times (dropOne k s) := by
  rw [times,Fin.sum_univ_succAbove _ k,hk,if_pos rfl]
  rfl

omit [Nontrivial A] in
theorem collapse {n : ℕ} (p : Dist A) (a : A) (s : Fin n → Bool) :
    ∃ l t : ℕ, n = l+t ∧ times s = (t:ℝ) ∧
    ∀ f : (A → ℕ) → ℝ, mean p (fun x => f (count (keep a s x))) =
      mean p (fun x : Sample A l => f (addCount a t (count x))) := by
  by_cases he : ∀ i, s i = false
  · refine ⟨n,0,rfl,by simp [times,he],fun f => ?_⟩
    have hx (x : Sample A n) : keep a s x = x := by funext i;simp [keep,he]
    have hz (c : A → ℕ) : addCount a 0 c = c := by funext j; simp [addCount]
    simp only [hx,hz]
  obtain ⟨k,hk⟩ := not_forall.mp he
  have ht : s k = true := Bool.eq_true_of_not_eq_false hk
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    obtain ⟨l,t,hn,hs,h⟩ := collapse p a (dropOne k s)
    refine ⟨l,t+1,by omega,?_,fun f => ?_⟩
    · rw [times_hit ht,hs,Nat.cast_succ,add_comm]
    simp_rw [remove_hit ht]
    let F := fun c => f (addCount a 1 c)
    rw [mean_drop p k (fun x => F (count (keep a (dropOne k s) x))),h F]
    simp only [F,addCount_succ]
termination_by n

end Votes.Phase.Force
#print axioms Votes.Phase.Force.collapse

