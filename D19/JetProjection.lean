import D19.JetPositive
import Mathlib.Data.Nat.Choose.Basic

/-! The projection slopes and the pole budgets for a slice of one Witt
vector. Positivity and Riemann--Roch concern the original two vectors. -/
namespace D19.Jet

theorem allowances {p w b : ℕ} (small : 12500000*w ≤ 6*budget p)
    (loss : b ≤ 83*w) :
    2*budget p + 12500000*b ≤ 5000000*twist p ∧ 40*(2*budget p+b) ≤ 81*budget p := by
  unfold budget at *
  omega

structure Symbol (p g d : ℕ) where
  weight : ℕ
  poles : ℕ
  q : ℕ
  small : 12500000*weight ≤ 6*budget p
  loss : poles ≤ 83*weight
  cost : q ≤ budget p
  nonneg : (2*(twist p : ℤ)-5*poles)*d ≤ 2*(q:ℤ)*(2*g-2 : ℤ)

def violates (g d : ℕ) := 0 < d ∧ 2500000*(2*g-2 : ℤ) < (d:ℤ)

/-- A nonvanishing symbol after allowing the derivative poles rules out
strict violation. Genus zero is included by working in the integers. -/
theorem slope {p g d : ℕ} (hp : 0 < p) (Z : Symbol p g d) : ¬ violates g d := by
  rintro ⟨pos,v⟩
  have h := (allowances Z.small Z.loss).1
  have tp : 0 < budget p := by unfold budget twist; positivity
  have cp : 0 < 2*(twist p : ℤ)-5*Z.poles := by omega
  have hn : 0 ≤ (2*g-2:ℤ) := by
    by_contra! hn
    have a := Z.nonneg
    have b := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*(Z.q:ℤ) by omega) hn.le
    have c := mul_pos cp (show (0:ℤ)<d by omega)
    omega
  have qc : 2*(Z.q : ℤ) ≤ 2500000*(2*(twist p : ℤ)-5*Z.poles) := by
    have := Z.cost
    omega
  linarith only [Z.nonneg,mul_le_mul_of_nonneg_right qc hn,mul_lt_mul_of_pos_left v cp]

open Finset
/-- The steps are indexed in reverse here, starting with the largest.
The sum is strictly below the available differentiation budget. -/
theorem steps (t : ℝ) (ht : 0 < t) :
    (∑ i ∈ range 83, t/12500000*(5/6)^i) < 6*t/12500000 := by
  have eq (n : ℕ) :
      (∑ i ∈ range n, t/12500000*(5/6)^i) + 6*t/12500000*(5/6)^n = 6*t/12500000 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      linarith
  linarith only [eq 83, show (0:ℝ)<6*t/12500000*(5/6)^83 by positivity]

/-- The nested support dimensions cannot drop at every step. The
input is local codimension at a common point in the last support. -/
theorem stabilization (codim : ℕ → ℕ) (nonzero : 0 < codim 0)
    (mono : Monotone codim) (last : codim 83 ≤ 83) :
    ∃ i < 83, codim i = i+1 ∧ codim (i+1) = i+1 := by
  by_contra! h
  have aux (j : ℕ) (hj : j ≤ 83) : j < codim j := by
    induction j with
    | zero => exact nonzero
    | succ j ih =>
      have z := ih (by omega)
      have m : codim j ≤ codim (j+1) := mono (Nat.le_succ j)
      change j+1 < codim (j+1)
      have y := h j (by omega)
      omega
  have := aux 83 le_rfl
  omega

end D19.Jet
