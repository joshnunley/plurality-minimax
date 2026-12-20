import VotePriorityLaw
import VotePivots

open Finset Function
noncomputable section
namespace Votes.Caps

variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

def raw (x : Sample A n) (i j : A) (k h : ℕ) (t : ℝ) :=
  pin k (count x i) * (pin h (count x j) * outside x i j k t)

theorem raw_cont (x : Sample A n) (i j : A) (k h : ℕ) :
    Continuous (raw x i j k h) :=
  continuous_const.mul (continuous_const.mul (outside_cont x i j k))

theorem combine_count (x : Sample A n) (i j : A) (b : ℕ) (w t : ℝ) :
    ∑ r ∈ range (n+1-b), w * raw x i j (r+b) r t =
    (if count x i = count x j + b then w else 0) * outside x i j (count x i) t := by
  have hi : count x i ≤ n :=
    (card_filter_le _ _).trans_eq (by simp)
  rw [sum_eq_single (count x j)]
  · by_cases h : count x i = count x j + b <;> simp [raw,pin,h]
  · intro r _ hr
    simp [raw,pin,hr.symm]
  intro hr
  rw [mem_range] at hr
  simp [raw,pin,show count x i ≠ count x j + b by omega]

theorem lid_diff (k h : ℕ) (t : ℝ) :
    lid k t h - lid k t ((h:ℤ)+1) =
      (if k = h then t else 0) + (if k = h+1 then 1-t else 0) := by
  unfold lid
  split_ifs <;> first | omega | ring

def chunk (x : Sample A n) (i j : A) (w : ℝ → ℝ) (b : ℕ) (t : ℝ) :=
  ∑ r ∈ range (n+1-b), w t * raw x i j (r+b) r t

theorem chunk_cont (x : Sample A n) (i j : A) {w : ℝ → ℝ} (hw : Continuous w) (b : ℕ) :
    Continuous (chunk x i j w b) := by
  unfold chunk
  exact continuous_finsetSum _ fun r _ => hw.mul (raw_cont _ _ _ _ _)

theorem chunk_avg (x : Sample A n) (i j : A) {w : ℝ → ℝ} (hw : Continuous w) (b : ℕ) :
    avg (chunk x i j w b) = ∑ r ∈ range (n+1-b),
      avg (fun t => w t * raw x i j (r+b) r t) :=
  avg_sum _ (fun r t => w t * raw x i j (r+b) r t) fun _ _ => hw.mul (raw_cont _ _ _ _ _)

variable [Nonempty A]

/-- Split a pivot into breaking a tie and joining the top from one behind. -/
theorem harm_split (x : Sample A n) {i j : A} (hj : j ≠ i) :
    harm x j i =
      (∑ r ∈ range (n+1), avg (fun t => t * raw x i j r r t)) +
      ∑ r ∈ range n, avg (fun t => (1-t) * raw x i j (r+1) r t) := by
  let u : ℝ → ℝ := fun t => t
  let v : ℝ → ℝ := fun t => 1-t
  have hu : Continuous u := continuous_id
  have hv : Continuous v := continuous_const.sub continuous_id
  have h : (fun t => priority x i t - priority (addVote j x) i t) =
      fun t => chunk x i j u 0 t + chunk x i j v 1 t := by
    funext t
    rw [priority_diff x hj,lid_diff,add_mul,chunk,chunk,combine_count,combine_count]
    rfl
  rw [harm,plurality_avg,plurality_avg,←avg_sub (priority_cont _ _) (priority_cont _ _),h,
    avg_add (chunk_cont _ _ _ hu _) (chunk_cont _ _ _ hv _),chunk_avg _ _ _ hu,chunk_avg _ _ _ hv]
  rfl

end Votes.Caps
#print axioms Votes.Caps.harm_split

