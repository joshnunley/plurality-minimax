import VoteFieldJump

open Finset Function Filter Topology
noncomputable section
namespace Votes.Phase.Sparse
open Votes.Small Votes.Poll
variable {A : Type} [Fintype A] [DecidableEq A] [Nontrivial A] {n m : ℕ}
  {p q : Dist A} {a b c e i j k : A} {x y r d : ℝ}

open Force
variable {l t : ℕ}

open Votes.Caps


def heightWord (e : A) (h k : ℕ) (r : ℝ) (x : Sample A n) :=
  pin h (count x e) * ∏ a ∈ univ.erase e, lid k r (count x a)

def heightWays (e : A) (n h k : ℕ) (r : ℝ) :=
  ways (uniform A).val (univ.erase e).toList k r ((n:ℤ)-h)

def heightFactor (e : A) (n h : ℕ) :=
  (n.factorial:ℝ) * atom ((uniform A).val e) h

theorem height_pin (e : A) (n h k : ℕ) (r : ℝ) :
    unifMean (fun x : Sample A n => heightWord e h k r x) =
    heightFactor e n h * heightWays e n h k r := by
  let S := (univ.erase e).toList
  let w := fun a : A => if a = e then pin h else cover k r a
  have he : w e = pin h := by simp [w]
  have hw (a : A) (ha : a ∈ univ.erase e) : w a = cover k r a :=
    if_neg (mem_erase.mp ha).1
  have hp (x : Sample A n) :
      heightWord e h k r x = ∏ a, w a (count x a) := by
    rw [heightWord,←mul_prod_erase _ _ (mem_univ e),he]
    congr 1
    exact prod_congr rfl fun a ha => by rw [hw a ha];rfl
  have hs : (e :: S).Nodup := by simp [S,Finset.nodup_toList]
  have ha : (e :: S).toFinset = univ := by simp [S]
  have hc : kernel (uniform A).val w S = kernel (uniform A).val (cover k r) S :=
    kernel_congr _ fun a h => hw a (mem_toList.mp h)
  simp_rw [hp]
  change moments (uniform A).val w n = _
  rw [multinomial _ _ hs ha,←extended_nat,pin_head _ _ _ _ he,
    heightFactor,mul_assoc,heightWays,←extended_ways,extended,extended,hc]

end Votes.Phase.Sparse
#print axioms Votes.Phase.Sparse.height_pin

