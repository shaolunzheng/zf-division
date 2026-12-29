/-!
# The counting step of Theorem 3

The orbits that map to a fixed orbit of `B` have weights `w 0 ≥ w 1 ≥ …`. They are cut into
slots of `n`, and at most one of the `n` weights of a slot is selected. So the first weights
of the slots bound the size of a fibre. This file proves the bound for their sum.
-/

namespace ZFDivision.Slots

/-- `sum w N = w 0 + … + w (N - 1)`. -/
def sum (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sum w N + w N

theorem sum_add (w : Nat → Nat) (N : Nat) : ∀ j, sum w (N + j) = sum w N + sum (fun i => w (N + i)) j
  | 0 => rfl
  | j + 1 => by
    show sum w (N + j) + w (N + j) = sum w N + (sum (fun i => w (N + i)) j + w (N + j))
    rw [sum_add w N j, Nat.add_assoc]

theorem le_sum {w : Nat → Nat} {x : Nat} : ∀ j, (∀ i, i < j → x ≤ w i) → j * x ≤ sum w j
  | 0, _ => by simp [sum]
  | j + 1, h => by
    have h1 := le_sum j fun i hi => h i (Nat.lt_succ_of_lt hi)
    have h2 := h j (Nat.lt_succ_self j)
    rw [Nat.succ_mul]
    exact Nat.add_le_add h1 h2

/-- The first weights of the slots after the first one are bounded by the weights before them. -/
theorem heads_le {n : Nat} {w : Nat → Nat} (anti : ∀ i j, i ≤ j → w j ≤ w i) : ∀ R,
    n * sum (fun r => w (n * (r + 1))) R ≤ sum (fun i => w (i + 1)) (n * R)
  | 0 => by simp [sum]
  | R + 1 => by
    have h1 := heads_le (n := n) anti R
    have h2 : n * w (n * (R + 1)) ≤ sum (fun i => w (n * R + i + 1)) n :=
      le_sum n fun i hi => anti _ _ (by rw [Nat.mul_succ]; omega)
    rw [Nat.mul_succ n R, sum_add _ (n * R) n]
    show n * (sum (fun r => w (n * (r + 1))) R + w (n * (R + 1))) ≤ _
    rw [Nat.mul_add]
    exact Nat.add_le_add h1 h2

/-- **The bound in Theorem 3.** If the weights decrease, are at most `k` and have a sum of at
most `m * k`, then the first weights of the slots have a sum of at most
`k + ⌊(m - 1) * k / n⌋`. -/
theorem slot_bound {n m k : Nat} (hn : 0 < n) (hm : 0 < m) {w : Nat → Nat}
    (anti : ∀ i j, i ≤ j → w j ≤ w i) (hk : w 0 ≤ k) (total : ∀ N, sum w N ≤ m * k) (R : Nat) :
    sum (fun r => w (n * r)) R ≤ k + (m - 1) * k / n := by
  cases R with
  | zero => exact Nat.zero_le _
  | succ R =>
    have h1 := heads_le (n := n) anti R
    have h2 := total (1 + n * R)
    rw [sum_add w 1 (n * R)] at h2
    have e2 : (fun i => w (1 + i)) = fun i => w (i + 1) := by funext i; rw [Nat.add_comm]
    have e1 : sum w 1 = w 0 := Nat.zero_add _
    rw [e1, e2] at h2
    have h3 := sum_add (fun r => w (n * r)) 1 R
    have e3 : (fun i => (fun r => w (n * r)) (1 + i)) = fun r => w (n * (r + 1)) := by
      funext i; rw [Nat.add_comm]
    have e4 : sum (fun r => w (n * r)) 1 = w 0 := by simp [sum]
    rw [e3, e4, Nat.add_comm 1 R] at h3
    rw [h3]
    have h4 : (m - 1) * k + k = m * k := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    -- It is enough to bound the part after `w 0`, with a loss of `k - w 0`.
    have h5 : sum (fun r => w (n * (r + 1))) R ≤ (k - w 0) + (m - 1) * k / n := by
      have h6 : k - w 0 ≤ n * (k - w 0) := Nat.le_mul_of_pos_left _ hn
      have h7 : n * sum (fun r => w (n * (r + 1))) R ≤ n * (k - w 0) + (m - 1) * k := by omega
      have h8 : sum (fun r => w (n * (r + 1))) R - (k - w 0) ≤ (m - 1) * k / n := by
        rw [Nat.le_div_iff_mul_le hn, Nat.mul_comm, Nat.mul_sub]
        omega
      omega
    omega

end ZFDivision.Slots
