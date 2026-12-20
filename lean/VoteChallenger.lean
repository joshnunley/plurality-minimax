import VoteTilt
import VoteTwoInputs

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} {p : A → ℝ} {S T : List A} {n : ℕ}

theorem event_perm (p : A → ℝ) (h : S.Perm T) (n : ℕ) (x y : ℝ) :
    event p S n x y = event p T n x y := by
  unfold event H J C D tieRow joinRow
  simp_rw [ways_perm p _ _ h]

theorem challenge_event (hp : ∀ i, 0 ≤ p i) (S : List A) (n : ℕ) {a j : A}
    (hj : 0 < p j) (ha : p j ≤ p a) {x z : ℝ} (hx : 0 ≤ x) (hz : x ≤ z) :
    event p (j::S) n x (p a) * event p (a::S) n z (p j) ≤
    event p (a::S) n x (p j) * event p (j::S) n z (p a) := by
  rw [event_score _ _ _ _ (hj.trans_le ha),event_score _ _ _ _ hj,
    event_score _ _ _ _ hj,event_score _ _ _ _ (hj.trans_le ha),mul_comm]
  simp_rw [mul_comm (z^_) (scoreC _ _ _ _ _),mul_comm (x^_) (scoreC _ _ _ _ _)]
  refine minor ?_ fun _ _ _ _ hij => pow_order hx hz hij
  intro k _ l _ hkl
  rcases hkl.eq_or_lt with rfl|h
  · exact le_rfl
  exact (score_order hp S n hj ha h).trans_eq (mul_comm _ _)

variable [Fintype A] [DecidableEq A] {i j a : A}

theorem split_rest (hj : j ≠ i) (haj : a ≠ j) :
    (rest i a).toList.Perm (j::((rest i a).erase j).toList) := by
  have h : j ∈ rest i a := rest_iff.mpr ⟨haj.symm,hj⟩
  simpa only [insert_erase h] using
    (Finset.toList_insert (a:=j) (s:=(rest i a).erase j) (notMem_erase j _))

theorem erase_rest (i a j : A) : (rest i a).erase j = (rest i j).erase a := by
  unfold rest
  rw [erase_right_comm]

variable [Nontrivial A]

theorem challenger (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (n : ℕ) :
    Phase.Challenger A n := by
  intro p q i a j h ha hj haj _ hp hle
  obtain ⟨r,hr,hu,he,hs⟩ := h
  let z : A → ℝ := fun b => q.val b / r
  have hi : p.val i ≤ z i := by
    unfold z
    rw [le_div_iff₀ hr,he];linarith
  have hz (b : A) (hb : b ≠ i) : z b = p.val b := by
    unfold z
    rw [hs b hb,mul_div_cancel_left₀ _ hr.ne']
  have hv (b : A) : ∀ c ∈ rest i b, z c = p.val c :=
    fun c hc => hz c (rest_iff.mp hc).2
  have hq (b : A) : pivot q n b i = r^n * overturn z n b i :=
    overturn_scaled q r hr n b i
  have hj' := split_rest ha haj.symm
  rw [erase_rest i j a] at hj'
  rw [poly_pivot p n a i,poly_pivot p n j i,hq,hq,
    overturn_eq (p:=p.val) (q:=p.val) (fun _ _ => rfl) ha,
    overturn_eq (p:=p.val) (q:=p.val) (fun _ _ => rfl) hj,
    overturn_eq (hv a) ha,overturn_eq (hv j) hj,hz j hj,hz a ha]
  simp_rw [event_perm p.val (split_rest hj haj),event_perm p.val hj']
  have hx := challenge_event p.nn ((rest i a).erase j).toList n hp hle (p.nn i) hi
  linarith only [mul_le_mul_of_nonneg_left hx
    (mul_nonneg (pow_nonneg hr.le n) (sq_nonneg (n.factorial:ℝ)))]

end Votes.Caps
#print axioms Votes.Caps.challenger

