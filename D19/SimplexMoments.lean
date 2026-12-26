import D19.Simplex

/-! Weighted second moments on integer simplices. The slack estimate
controls lost tuples without any limiting argument. -/

noncomputable section
namespace D19.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def lin (c : I → ℝ) (a : I → ℕ) : ℝ := ∑ i, c i * a i

theorem lin_sq (t : ℕ) (c : I → ℝ) :
    ∑ a ∈ points I t, (lin c a)^2 = ∑ i, ∑ j, c i * c j * second t i j := by
  unfold lin second
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring


theorem moment (t : ℕ) (c : I → ℝ) :
    dim I*(dim I+1)*(∑ a ∈ points I t, (lin c a)^2) =
    count I t*(t*((t:ℝ)-1)*(∑ i, c i)^2 + t*(t+dim I)*(∑ i, c i^2)) := by
  rw [lin_sq]
  calc
    _ = ∑ i, ∑ j, (count I t*(t*((t:ℝ)-1)) * (c i * c j) +
        if j=i then count I t*(t*(t+dim I))*(c i)^2 else 0) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      have h := matrix t i j
      by_cases hj : j=i
      · subst j
        rw [if_pos rfl] at h ⊢
        linear_combination (c i)^2*h
      · rw [if_neg hj] at h ⊢
        linear_combination c i*c j*h
    _ = _ := by
      simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,← mul_sum,← sum_mul]
      ring

def layer (t s : ℕ) (i : I) :=
  ∑ a ∈ points I t, if a i < s then (1 : ℝ) else 0

theorem layer_one (t s : ℕ) (i j : I) :
    ∑ a ∈ points I t, (if a i < s then (1:ℝ) else 0)*(a j) ≤
    count I t*s := by
  let F (m : ℕ) := ((min m s : ℕ) : ℝ)
  have upper : ∑ a ∈ points I t, F (a i) ≤ count I t*s := by
    calc
      _ ≤ ∑ _a ∈ points I t, (s : ℝ) := sum_le_sum fun a _ => by
        dsimp only [F]
        exact_mod_cast min_le_right (a i) s
      _ = _ := by simp [count]
  by_cases he : i = j
  · subst j
    refine le_trans (sum_le_sum ?_) upper
    intro a _
    dsimp only [F]
    split
    · rw [one_mul, min_eq_left (by omega)]
    · rw [zero_mul]
      positivity
  · rw [shift t he F (by simp [F])] at upper
    convert upper using 1
    apply sum_congr rfl
    intro a _
    dsimp only [F]
    split
    · rw [min_eq_left (by omega : a i + 1 ≤ s),min_eq_left (by omega : a i ≤ s)]
      push_cast
      ring
    · rw [min_eq_right (by omega : s ≤ a i + 1),min_eq_right (by omega : s ≤ a i)]
      ring

theorem layer_le (t s : ℕ) (i : I) :
    layer t s i*t ≤ dim I*count I t*s := by
  calc
    _ = ∑ a ∈ points I t, ∑ j, (if a i < s then (1:ℝ) else 0)*(a j) := by
      unfold layer
      rw [sum_mul]
      apply sum_congr rfl
      intro a ha
      rw [← mul_sum, total t ha]
    _ ≤ ∑ _j : I, count I t*s := by
      rw [sum_comm]
      exact sum_le_sum fun j _ => layer_one t s i j
    _ = _ := by simp [dim,mul_assoc]

end D19.Simplex
