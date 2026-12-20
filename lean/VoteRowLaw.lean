import VoteMarkPair
import VoteSeries

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} [Fintype A] [DecidableEq A] {i j : A}

theorem raw_mix {p q : A → ℝ} (ho : ∀ a ∈ rest i j, p a = q a)
    (hj : j ≠ i) (n k h : ℕ) {w : ℝ → ℝ} (hw : Continuous w) :
    ∑ x : Sample A n, mass p x * avg (fun t => w t * raw x i j k h t) =
      (n.factorial:ℝ) * atom (p i) k * atom (p j) h *
        avg (fun t => w t * ways q (rest i j).toList k t ((n:ℤ)-k-h)) := by
  let v := fun (x : Sample A n) (t : ℝ) => mass p x * (w t * raw x i j k h t)
  have hv : ∀ x ∈ (univ : Finset (Sample A n)), Continuous (v x) :=
    fun x _ => continuous_const.mul (hw.mul (raw_cont x _ _ _ _))
  have he (x : Sample A n) : mass p x * avg (fun t => w t * raw x i j k h t) =
      avg (v x) := (avg_left _ _).symm
  simp_rw [he]
  rw [←avg_sum univ v hv,←avg_left]
  apply congrArg avg
  funext t
  have hr := raw_sum p hj n k h t
  rw [ways_congr (q:=q) (fun _ ha => ho _ (mem_toList.mp ha))] at hr
  unfold v
  simp_rw [mul_left_comm (mass p _) (w t),← mul_sum,hr]
  ring

theorem tie_mass {p q : A → ℝ} (ho : ∀ a ∈ rest i j, p a = q a)
    (hj : j ≠ i) (n k : ℕ) :
    ∑ x : Sample A n, mass p x * avg (fun t => t * raw x i j k k t) =
      (n.factorial:ℝ) * (C q (rest i j).toList n k * (p i*p j)^k) := by
  have he : (n:ℤ)-k-k = residual n k := by unfold residual;omega
  rw [raw_mix ho hj n k k (show Continuous (fun t : ℝ => t) from continuous_id),he,C,
    atom_nat,atom_nat,ff,mul_pow]
  unfold tieRow
  ring

theorem join_mass {p q : A → ℝ} (ho : ∀ a ∈ rest i j, p a = q a)
    (hj : j ≠ i) (n k : ℕ) :
    ∑ x : Sample A n, mass p x * avg (fun t => (1-t) * raw x i j (k+1) k t) =
      (n.factorial:ℝ) * (p i * (D q (rest i j).toList n (k+1) * (p i*p j)^k)) := by
  have he : (n:ℤ)-((k+1:ℕ):ℤ)-k = residual n (k+1)+1 := by unfold residual;omega
  rw [raw_mix ho hj n (k+1) k (show Continuous (fun t : ℝ => 1-t) from
      continuous_const.sub continuous_id),he,D,atom_nat,atom_nat,ff,mul_pow,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  unfold joinRow
  have hx : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  field_simp

end Votes.Caps
#print axioms Votes.Caps.tie_mass
#print axioms Votes.Caps.join_mass

