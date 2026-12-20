import VoteMixedBound
import VoteTabulate

open Finset Function
noncomputable section
namespace Votes.Caps

structure Boxes (A : Type) where
  p : A → ℝ
  nn : ∀ a, 0 ≤ p a
  S : List A
  n : ℕ

namespace Boxes

variable {A : Type} (q : Boxes A) {k l g u v i j : ℕ} {s t : ℝ}

def F (k u : ℕ) : Fn := fun t => residuals q.p q.S q.n k t u

theorem poly (k u : ℕ) : PolyNN (q.F k u) :=
  PolyNN.ways_poly q.nn _ _ _

theorem fnn (k u : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ q.F k u t := (q.poly _ _).nn ht.1

theorem fmax (k u : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    q.F k u t ≤ q.F k u 1 :=
  (ways_le q.nn ht (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    (show Before k t k 1 from Or.inr ⟨rfl,ht.2⟩) q.S).mono _

theorem trade (h : l < k) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hi : i ≤ u) (hu : u + 3*l ≤ j + 3*k) (hsum : i+j = u+v) :
    q.F k i s * q.F l j t ≤ q.F k u s * q.F l v t := by
  rw [mul_comm,mul_comm (q.F k u s)]
  unfold F residuals
  exact (ways_le q.nn ht hs (show Before l t k s from Or.inl h) q.S).balance
    (ways_good q.nn ht q.S l) (ways_good q.nn hs q.S k) (by omega) (by omega) (by omega)

theorem reflect (h : l ≤ k) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hts : t ≤ s) (hi : i + 3*l ≤ j + 3*k) :
    q.F k i s * q.F l j t ≤ q.F k i t * q.F l j s := by
  rw [mul_comm,mul_comm (q.F k i t)]
  unfold F residuals
  exact ways_jump q.nn ht hs (show Jump t 0 s from Or.inl ⟨rfl,hts⟩) h (by omega) q.S

theorem equal (hk : 0 < k) (h : i ≤ j) :
    T (q.F k i) * B (q.F k (j+1)) ≤ T (q.F k j) * B (q.F k (i+1)) := by
  unfold F residuals
  simp only [Nat.cast_succ,← add_assoc]
  exact equal_mix q.nn q.S hk (by omega)

def W (k l g : ℕ) := q.F k 0 1 * B (q.F l (g+1)) / 6

theorem W_nn (k l g : ℕ) : 0 ≤ q.W k l g :=
  div_nonneg (mul_nonneg ((q.poly _ _).nn zero_le_one) (B_nonneg (q.poly _ _))) (by norm_num)

theorem mixed {a c d : ℝ} (h : l < k) (hg : 1 ≤ g)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hd' : a-c ≤ d) :
    a * (TT (q.F k 0) * B (q.F l (g+1))) + c * (TB (q.F k 1) * T (q.F l g)) ≤
    a * (T (q.F k g) * TB (q.F l 1)) + c * (B (q.F k (g+1)) * TT (q.F l 0)) +
      d * q.W k l g := by
  refine mixed_integral (q.poly _ _) (q.poly _ _) (q.poly _ _) (q.poly _ _) (q.poly _ _)
    (q.poly _ _) (q.poly _ _) (q.poly _ _) ha hc hd hd' (fun _ hs => q.fmax k 0 hs) ?_ ?_
  · intro s hs t ht
    exact ⟨q.trade h hs ht (by omega) (by omega) (by omega),
      q.trade h hs ht (by omega) (by omega) (by omega),
      q.trade h hs ht (by omega) (by omega) (by omega)⟩
  intro s hs t ht hts
  exact q.reflect h.le hs ht hts (by omega)

theorem same (hk : 0 < k) (g : ℕ) :
    TT (q.F k 0) * B (q.F k (g+1)) ≤ T (q.F k g) * TB (q.F k 1) + q.W k k g :=
  mixed_equal (q.poly _ _) (q.poly _ _) (q.poly _ _) (q.poly _ _) (q.equal hk (Nat.zero_le g))

end Boxes

end Votes.Caps
#print axioms Votes.Caps.Boxes.mixed
#print axioms Votes.Caps.Boxes.same

