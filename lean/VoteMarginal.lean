import VoteRegular

open Finset Function
noncomputable section
namespace Votes.Caps

variable {p t : ℝ} {k l : ℕ} {f g : Row} {x y : ℤ}

theorem box_support (p : ℝ) (k : ℕ) (t : ℝ) (i : ℤ) (hi : box p k t i ≠ 0) :
    i ∈ Icc 0 (k:ℤ) := by
  simp only [box,atom,lid] at hi
  rw [mem_Icc]
  split_ifs at hi <;> first | omega | simp at hi

def edge (p : ℝ) (k : ℕ) (d : ℤ) (f : Row) (x : ℤ) :=
  atom p (k+d) * f (x-(k+d))

theorem edge_nn (hp : 0 ≤ p) (hf : Regular f) (k : ℕ) (d x : ℤ) :
    0 ≤ edge p k d f x :=
  mul_nonneg (atom_nn hp _) (hf.nn _)

theorem slide (hp : 0 ≤ p) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hf : Regular f) (hg : Regular g) (hfg : Lower f g)
    (hkl : k ≤ l) (hxy : y ≤ x) {d : ℤ} (hd : 0 ≤ d)
    (i : ℤ) (hi : i ≤ k) :
    box p k t i * f (x-i) * edge p l d g y ≤
    box p l t (i+(l-k:ℤ)) * g (y-(i+(l-k:ℤ))) * edge p k d f x := by
  have hw : lid l t (i+(l-k:ℤ)) = lid k t i := by
    unfold lid
    split_ifs <;> first | rfl | omega
  have ha := atom_shape hp i (i+(l-k:ℤ)) (k+d) (l+d) (by omega) (by omega) (by omega)
  have hb := hfg.balance hf hg (a:=y-(l+d)) (b:=x-(k+d))
    (c:=y-(i+(l-k:ℤ))) (d:=x-i) (by omega) (by omega) (by omega)
  unfold box edge
  rw [hw]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul ha hb
    (mul_nonneg (hf.nn _) (hg.nn _)) (mul_nonneg (atom_nn hp _) (atom_nn hp _)))
    (lid_nn ht k i)]

/-- At fixed total, compare the weight added by increasing one cap to the
previous weight. Allow a different total and caps on the other row. -/
theorem marginal (hp : 0 ≤ p) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hf : Regular f) (hg : Regular g) (hfg : Lower f g)
    (hkl : k ≤ l) (hxy : y ≤ x) {d : ℤ} (hd : 0 ≤ d) :
    conv (box p k t) f x * edge p l d g y ≤
    conv (box p l t) g y * edge p k d f x := by
  let shift := fun i : ℤ => i + (l-k:ℤ)
  have hs : (Icc 0 (k:ℤ)).image shift ⊆ Icc 0 (l:ℤ) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [mem_Icc] at hi ⊢
    unfold shift
    omega
  have hi : Set.InjOn shift ↑(Icc 0 (k:ℤ)) := fun _ _ _ _ he => add_right_cancel he
  rw [conv_eq (box_support p k t),conv_eq (box_support p l t),sum_mul,sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ =>
    mul_nonneg (mul_nonneg (box_nn hp ht l i) (hg.nn _)) (edge_nn hp hf k d x)))
  rw [sum_image hi]
  exact sum_le_sum fun i h => slide hp ht hf hg hfg hkl hxy hd i (mem_Icc.mp h).2

end Votes.Caps
#print axioms Votes.Caps.marginal

