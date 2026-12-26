import D19.JetProjection

/-! A lattice version of the simplex volume bound for the length of an
ideal with high weighted index. No asymptotic or real volume is needed. -/

namespace D19.Jet
open Finset Boxes Simplex

variable {I : Type} [Fintype I] [DecidableEq I]

theorem cards_succ (i : I) (t : ℕ) :
    (points I (t+1)).card*(t+1) = (points I t).card*(t+Fintype.card I) := by
  have r : first (t+1) i = first t i + count I t := by
    unfold first count
    rw [raise t i (fun a => (a i:ℝ)) (by intro a e; simp [e])]
    simp [sum_add_distrib]
  have eq : count I (t+1)*((t:ℝ)+1) = count I t*((t:ℝ)+dim I) := by
    have z := first_total (t+1) i
    rw [r,Nat.cast_add,Nat.cast_one] at z
    linarith only [z,first_total t i]
  unfold count dim at eq
  exact_mod_cast eq

theorem compositions_lower (I : Type) [Fintype I] [DecidableEq I] (t : ℕ) :
    (t+Fintype.card I).factorial ≤
      t.factorial*(Fintype.card I).factorial*(points (Option I) t).card := by
  induction t with
  | zero =>
    have h := count_pos (none : Option I) 0
    unfold count at h
    have e : 0 < (points (Option I) 0).card := by exact_mod_cast h
    simpa using Nat.le_mul_of_pos_right (Fintype.card I).factorial e
  | succ t ih =>
    have r := cards_succ (none : Option I) t
    rw [Fintype.card_option,← Nat.add_assoc] at r
    rw [Nat.succ_add,Nat.factorial_succ,Nat.factorial_succ t]
    apply le_trans (Nat.mul_le_mul_left _ ih)
    rw [mul_comm, mul_assoc (t.factorial*(Fintype.card I).factorial), ← r]
    apply le_of_eq
    ring

theorem compositions_power (I : Type) [Fintype I] [DecidableEq I] (t : ℕ) :
    (t+1)^Fintype.card I ≤ (Fintype.card I).factorial*(points (Option I) t).card := by
  have pow (k : ℕ) : t.factorial*(t+1)^k ≤ (t+k).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,Nat.factorial_succ,pow_succ,← mul_assoc,mul_comm _ (t+1)]
      exact Nat.mul_le_mul (by omega) ih
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos t)
  rw [← mul_assoc]
  exact (pow _).trans (compositions_lower I t)

theorem weighted_lattice {w : I → ℕ} (pos : ∀ i, 0 < w i) (t : ℕ) :
    (t+1)^Fintype.card I ≤ (Fintype.card I).factorial *
      ((indices w t).card * ∏ i, w i) := by
  apply le_trans (compositions_power I t)
  apply Nat.mul_le_mul_left
  have cw : (cube w).card = ∏ i, w i := by simp [cube,Fintype.card_piFinset]
  rw [← cw,← card_product]
  apply card_le_card_of_injOn (fun a => (code w a, rems w a))
  · intro a ha
    have n := code_total w t ha
    exact mem_product.mpr ⟨(mem_indices pos).mpr (show energy w (code w a) ≤ t by omega),
      cube_mem.mpr fun i => Nat.mod_lt _ (pos i)⟩
  · intro a ha b hb h
    exact (repack w ha).symm.trans ((congrArg (pack w t) h).trans (repack w hb))

theorem weighted_rational {w : I → ℕ} (pos : ∀ i, 0 < w i)
    (v : ℕ) {d : ℕ} (hd : 0 < d) :
    v^Fintype.card I ≤ (Fintype.card I).factorial *
      ((indices w (v/d)).card * ∏ i, w i) * d^Fintype.card I := by
  have e : v ≤ (v/d+1)*d := by
    rw [add_mul,one_mul,mul_comm (v/d)]
    have := Nat.div_add_mod v d
    have := Nat.mod_lt v hd
    omega
  apply le_trans (Nat.pow_le_pow_left e _)
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (weighted_lattice pos _)

theorem slots_product (j : ℕ → ℕ) (hj : StrictMono j) (h0 : 0 < j 0) (k : ℕ) :
    k.factorial ≤ ∏ i ∈ range k, j i := by
  have e (i : ℕ) : i+1 ≤ j i := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      have : j i < j (i+1) := hj (Nat.lt_succ_self i)
      change i+1+1 ≤ j (i+1)
      omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ,prod_range_succ,mul_comm]
    exact Nat.mul_le_mul ih (e _)

end D19.Jet
