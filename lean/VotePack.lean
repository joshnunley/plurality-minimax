import VotePackStep

open Finset Function
noncomputable section
namespace Votes.Phase.Pack
open Votes.Small
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n : ℕ}
  {p : Dist A} {a b c e : A}

theorem concentrate {p : Dist A} (n : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (hb : 0 < p.val b) (hab : p.val b < p.val a) (hl : second p a b) :
    ∃ q : Dist A, q.val a = p.val a ∧ q.val b = p.val b ∧ second q a b ∧
      (thin q b).card ≤ 1 ∧ bound n a b d q.val ≤ bound n a b d p.val := by
  by_cases hc : (thin p b).card ≤ 1
  · exact ⟨p,rfl,rfl,hl,hc,le_rfl⟩
  obtain ⟨q,hqa,hqb,hql,hlt,hq⟩ := step n hd hb hab hl (lt_of_not_ge hc)
  obtain ⟨z,hza,hzb,hzl,hzc,hz⟩ :=
    concentrate (p:=q) n hd (hb.trans_eq hqb.symm) (by rwa [hqb,hqa]) hql
  exact ⟨z,hza.trans hqa,hzb.trans hqb,hzl,hzc,hz.trans hq⟩
termination_by (thin p b).card

/-- A strict derivative test for profiles with at most one positive share
below second place. All zero shares are retained in the benchmark. -/
def Test (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :=
  ∀ (p : Dist A) (a b : A), 0 < p.val b → p.val b < p.val a → second p a b →
    (thin p b).card ≤ 1 →
    1 - law (P A n) p.val a + law (P A n) p.val b <
      (cutoff A n + (p.val a-p.val b)) * change (P A n) p (move b a) b

theorem apply_test (ht : Test A (n+1)) : TopAlternative A (n+1) := by
  intro p a b ha hne hb hl
  right
  have hab := ha b hne
  have hd := add_nonneg (cutoff_pos (A:=A) (Nat.succ_pos n)).le (sub_nonneg.mpr hab.le)
  obtain ⟨q,hqa,hqb,hql,hqc,hq⟩ := concentrate n hd hb hab hl
  have h := ht q a b (hb.trans_eq hqb.symm) (by rwa [hqb,hqa]) hql hqc
  rw [hqa,hqb] at h
  rw [bound,bound,transfer_eq,transfer_eq] at hq
  linarith only [hq,h]

theorem cutoff_from_packed (hn : 0 < n)
    (ht : 3 ≤ Fintype.card A → 5 ≤ n → Test A n) : Conclusion A n := by
  apply cutoff_from_leader hn
  cases n with
  | zero => omega
  | succ k => exact fun hm hk => apply_test (ht hm hk)

end Votes.Phase.Pack
#print axioms Votes.Phase.Pack.concentrate
#print axioms Votes.Phase.Pack.cutoff_from_packed

