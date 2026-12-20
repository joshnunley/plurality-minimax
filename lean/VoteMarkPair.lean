import VoteSplit

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type}

theorem ways_congr {p q : A → ℝ} {S : List A} (hp : ∀ a ∈ S, p a = q a)
    (k : ℕ) (t : ℝ) : ways p S k t = ways q S k t := by
  unfold ways
  induction S with
  | nil => rfl
  | cons a S ih =>
    rw [stack_cons,stack_cons,hp a (by simp),ih (fun b hb => hp b (by simp [hb]))]

variable [Fintype A] [DecidableEq A] {n : ℕ} {i j : A}

def weights (i j : A) (k h : ℕ) (t : ℝ) (a : A) : Coefs :=
  if a = i then pin k else if a = j then pin h else cover k t a

theorem weights_rest (i j : A) (k h : ℕ) (t : ℝ) {a : A} (ha : a ∈ rest i j) :
    weights i j k h t a = cover k t a := by simp [weights,(rest_iff.mp ha).1,(rest_iff.mp ha).2]

theorem raw_prod (x : Sample A n) (hj : j ≠ i) (k h : ℕ) (t : ℝ) :
    raw x i j k h t = ∏ a, weights i j k h t a (count x a) := by
  rw [←mul_prod_erase _ _ (mem_univ i),
    ←mul_prod_erase _ _ (mem_erase.mpr ⟨hj,mem_univ _⟩)]
  rw [show weights i j k h t i = pin k by simp [weights],
    show weights i j k h t j = pin h by simp [weights,hj],raw]
  congr 1
  congr 1
  exact prod_congr rfl fun a ha => by rw [weights_rest _ _ _ _ _ ha];rfl

theorem kernel_rest (p : A → ℝ) (hj : j ≠ i) (n k h : ℕ) (t : ℝ) :
    kernel p (weights i j k h t) (i::j::(rest i j).toList) n =
      atom (p i) k * (atom (p j) h * ways p (rest i j).toList k t ((n:ℤ)-k-h)) := by
  have hc : kernel p (weights i j k h t) (rest i j).toList =
      kernel p (cover k t) (rest i j).toList :=
    kernel_congr p fun _ ha => weights_rest _ _ _ _ _ (mem_toList.mp ha)
  have hi : weights i j k h t i = pin k := by simp [weights]
  have hh : weights i j k h t j = pin h := by simp [weights,hj]
  rw [←extended_nat,pin_head _ _ _ _ hi,pin_head _ _ _ _ hh,←extended_ways,
    extended,extended,hc]

theorem list_nodup (hj : j ≠ i) : (i::j::(rest i j).toList).Nodup := by
  simp [List.nodup_cons,hj.symm,rest_iff,Finset.nodup_toList]

theorem list_all (i j : A) : (i::j::(rest i j).toList).toFinset = univ := by
  ext a
  by_cases hi : a = i
  · simp [hi]
  by_cases hj : a = j <;> simp [hi,hj,rest_iff]

theorem raw_sum (p : A → ℝ) (hj : j ≠ i) (n k h : ℕ) (t : ℝ) :
    ∑ x : Sample A n, mass p x * raw x i j k h t =
      (n.factorial:ℝ) * (atom (p i) k *
        (atom (p j) h * ways p (rest i j).toList k t ((n:ℤ)-k-h))) := by
  rw [←kernel_rest p hj,←multinomial p _ (list_nodup hj) (list_all i j)]
  exact sum_congr rfl fun x _ => by rw [raw_prod x hj]

end Votes.Caps
#print axioms Votes.Caps.raw_sum

