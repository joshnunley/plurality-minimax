import VoteMarginal

open Finset Function
noncomputable section
namespace Votes.Caps

variable {p t s : ℝ} {k l b : ℕ} {f g : Row} {x y : ℤ}

def Jump (t : ℝ) (b : ℕ) (s : ℝ) := (b = 0 ∧ t ≤ s) ∨ b = 1

theorem Jump.before (h : Jump t b s) (k : ℕ) : Before k t (k+b) s := by
  rcases h with ⟨rfl,h⟩|rfl
  · exact Or.inr ⟨rfl,h⟩
  exact Or.inl (by omega)

def inc (t : ℝ) (b : ℕ) (s : ℝ) := if b = 0 then s-t else 1-t

def extra (b : ℕ) (s : ℝ) := if b = 0 then (0:ℝ) else s

theorem diff_box (p : ℝ) (h : Jump t b s) (k : ℕ) (i : ℤ) :
    box p (k+b) s i = box p k t i +
      (if i = k then inc t b s * atom p i else 0) +
      (if i = (k:ℤ)+1 then extra b s * atom p i else 0) := by
  rcases h with ⟨rfl,_⟩|rfl <;>
    simp only [box,lid,inc,extra,Nat.cast_add,Nat.cast_one,add_zero] <;>
    split_ifs <;> first | contradiction | omega | ring

theorem diff_conv (p : ℝ) (h : Jump t b s) (k : ℕ) (f : Row) (x : ℤ) :
    conv (box p (k+b) s) f x = conv (box p k t) f x +
      inc t b s * edge p k 0 f x + extra b s * edge p k 1 f x := by
  let S := Icc (0:ℤ) ((k:ℤ)+1)
  have h₁ : ∀ i, box p k t i ≠ 0 → i ∈ S := by
    intro i hi
    have ha := mem_Icc.mp (box_support p k t i hi)
    exact mem_Icc.mpr ⟨ha.1,by omega⟩
  have h₂ : ∀ i, box p (k+b) s i ≠ 0 → i ∈ S := by
    intro i hi
    have ha := mem_Icc.mp (box_support p (k+b) s i hi)
    exact mem_Icc.mpr ⟨ha.1,by rcases h with ⟨rfl,_⟩|rfl <;> omega⟩
  have hm : (k:ℤ) ∈ S := mem_Icc.mpr ⟨by omega,by omega⟩
  have hn : (k:ℤ)+1 ∈ S := mem_Icc.mpr ⟨by omega,le_rfl⟩
  rw [conv_eq h₂,conv_eq h₁]
  simp only [diff_box p h k,add_mul,ite_mul,zero_mul,sum_add_distrib,
    sum_ite_eq',if_pos hm,if_pos hn,edge,add_zero,mul_assoc]

theorem jump_ratio (hp : 0 ≤ p) (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (h : Jump t b s) (hf : Regular f) (hg : Regular g) (hfg : Lower f g)
    (hkl : k ≤ l) (hxy : y ≤ x) :
    conv (box p k t) f x * conv (box p (l+b) s) g y ≤
    conv (box p (k+b) s) f x * conv (box p l t) g y := by
  have hi : 0 ≤ inc t b s := by
    rcases h with ⟨rfl,h'⟩|rfl
    · exact sub_nonneg.mpr h'
    exact sub_nonneg.mpr ht.2
  have he : 0 ≤ extra b s := by
    unfold extra
    split <;> first | exact le_rfl | exact hs.1
  rw [diff_conv p h l,diff_conv p h k]
  linarith only [mul_le_mul_of_nonneg_left (marginal hp ht hf hg hfg hkl hxy
    (show (0:ℤ) ≤ 0 by omega)) hi,
    mul_le_mul_of_nonneg_left (marginal hp ht hf hg hfg hkl hxy
    (show (0:ℤ) ≤ 1 by omega)) he]

end Votes.Caps
#print axioms Votes.Caps.jump_ratio

