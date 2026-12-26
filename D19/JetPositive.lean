import D19.JetRounding

/-! Positivity survives elimination of the incomplete boundary boxes.
The last implication isolates Riemann--Roch and the geometric filtration. -/
noncomputable section
namespace D19.Jet
open Simplex Boxes Finset

theorem sum_slack {I : Type} [Fintype I] [DecidableEq I] (w : I → ℕ) (t : ℕ)
    {f g : (Option I → ℕ) → ℝ}
    (h : ∀ a : Option I → ℕ, (∑ i, a i)=t+slack w →
      (¬kept w t a → a none < slack w) → f a ≤ g a) :
    ∑ a ∈ points (Option I) (t+slack w), f a ≤ ∑ a ∈ points (Option I) (t+slack w), g a :=
  sum_le_sum fun a ha => h a (Simplex.mem.mp ha) (lost w t ha)

def penalty (p : ℕ) (a : Index → ℕ) :=
  (if a none < slack (wt p) then (1:ℝ) else 0)*(top p : ℝ)^2

theorem comparison {p : ℕ} (hp : 0 < p) (a : Index → ℕ) (ha : (∑ i, a i) = top p)
    (hbad : ¬kept (wt p) (budget p) a → a none < slack (wt p)) :
    value a - 2*(top p : ℝ)^2/1000000 - 8*(twist p:ℝ)*lin cX a - penalty p a ≤
      if kept (wt p) (budget p) a then lower p (code (wt p) a) else 0 := by
  have le (d) (hd : d=cX ∨ d=cY) : |lin d a| ≤ (top p : ℝ) := by
    have z := lin_abs d hd a
    rw [ha] at z
    exact z
  have hx := le _ (Or.inl rfl)
  have hy := le _ (Or.inr rfl)
  split
  next h =>
    have lg (d) (hd : d=cX ∨ d=cY) :
        |lin d (ground (wt p) (code (wt p) a))| ≤ (top p : ℝ) := by
      refine le_trans (lin_abs d hd _) ?_
      rw [Fintype.sum_option]
      dsimp only [ground]
      rw [zero_add]
      change (energy (wt p) (code (wt p) a) : ℝ) ≤ (top p : ℝ)
      exact Nat.cast_le.mpr (Nat.le_trans h (Nat.le_add_right (budget p) (slack (wt p))))
    obtain ⟨lo,_,u,v⟩ := scales hp
    have ge : 0 ≤ penalty p a := mul_nonneg (by split <;> norm_num) (sq_nonneg _)
    apply le_trans (sub_le_self _ ge)
    exact numerical (by exact_mod_cast lo) (by exact_mod_cast u) (by exact_mod_cast v)
      hx hy (lg _ (Or.inl rfl)) (lg _ (Or.inr rfl))
      (compare _ (positive hp) a _ (Or.inl rfl)) (compare _ (positive hp) a _ (Or.inr rfl))
  next h =>
    unfold penalty value Q
    rw [if_pos (hbad h),one_mul]
    have bd := mul_self_le_mul_self (abs_nonneg _) hx
    rw [← sq,sq_abs] at bd
    have pn : 0≤lin cX a := by
      unfold lin
      apply sum_nonneg
      intro i _
      apply mul_nonneg _ (Nat.cast_nonneg _)
      cases i with
      | none => exact le_rfl
      | some i => exact div_nonneg zero_le_one (Nat.cast_nonneg (order i.2))
    linarith only [bd,sq_nonneg (lin cY a),sq_nonneg (top p:ℝ),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (twist p)) pn]

theorem layer_penalty {p : ℕ} (hp : 0 < p) :
    ∑ a ∈ points Index (top p), penalty p a ≤
    1/1000000*count Index (top p)*(top p:ℝ)^2 := by
  have w := layer_le (top p) (slack (wt p)) (none : Index)
  rw [constants.1] at w
  have h : 10000000000*(slack (wt p) : ℝ) ≤ top p := by
    exact_mod_cast (scales hp).2.2.2
  have a := mul_le_mul_of_nonneg_left h (count_pos (none : Index) (top p)).le
  have b : 0 ≤ count Index (top p)*(top p:ℝ) :=
    mul_nonneg (count_pos (none : Index) (top p)).le (Nat.cast_nonneg _)
  have k : layer (top p) (slack (wt p)) (none : Index)*top p ≤
      1/1000000*count Index (top p)*top p := by linarith
  unfold penalty
  rw [← sum_mul,sq,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right k (Nat.cast_nonneg _)

theorem positive_sum {p : ℕ} (hp : 0 < p) :
    0 < ∑ e ∈ indices (wt p) (budget p), lower p e := by
  have mx := positive_moment (scales hp).2.1
  have c := sum_slack (wt p) (budget p) (comparison hp)
  rw [← show top p=budget p+slack (wt p) from rfl] at c
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at c
  have card : ((points Index (top p)).card : ℝ) = count Index (top p) := rfl
  have bs := box_sum (positive hp) (budget p) (lower p)
  rw [← show top p=budget p+slack (wt p) from rfl] at bs
  rw [card,bs] at c
  have u : (0:ℝ) < top p := by
    exact_mod_cast (show 0 < top p by have := (scales hp).2.1; omega)
  have v := mul_pos (count_pos (none : Index) (top p)) (sq_pos_of_pos u)
  have b := layer_penalty hp
  by_contra! hn
  have e := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) (cube (wt p)).card) hn
  have q := mul_le_mul_of_nonneg_left (first_moment (top p))
    (Nat.cast_nonneg (α:=ℝ) (twist p))
  have h' : 10000*(twist p : ℝ) ≤ top p := by exact_mod_cast (scales hp).2.2.1
  have u' := mul_le_mul_of_nonneg_right h'
    (mul_nonneg (count_pos (none : Index) (top p)).le u.le)
  linarith only [mx,c,b,v,e,q,u']

/-- Geometric inputs on a fixed reduction, after pulling back to the flag
modification. The lines are indexed by actual exponent vectors. -/
structure Filtration (p : ℕ) (N : ℕ) where
  chi : (Slot → ℕ) → ℝ
  h2 : (Slot → ℕ) → ℝ
  rrFormula : ∀ e ∈ indices (wt p) (budget p),
    chi e = rr (twist p) (lin cX (ground (wt p) e)) (lin cY (ground (wt p) e))
  restriction : ∀ e ∈ indices (wt p) (budget p),
    h2 e ≤ ((twist p:ℝ)+1)*(16+32*twist p+1)
  flag : (∑ e ∈ indices (wt p) (budget p), (chi e-h2 e)) ≤ N

theorem section_pos {p N : ℕ} (hp : 0 < p) (F : Filtration p N) : 0 < N := by
  have h : (1:ℝ) ≤ twist p := by
    exact_mod_cast (show 1 ≤ twist p by have := (scales hp).1; omega)
  have b : ((twist p:ℝ)+1)*(16+32*twist p+1) ≤ 98*(twist p:ℝ)^2 := by
    nlinarith [sq_nonneg ((twist p:ℝ)-1)]
  have u : (0:ℝ) < N := by
    refine lt_of_lt_of_le (positive_sum hp) (le_trans (sum_le_sum ?_) F.flag)
    intro e he
    rw [F.rrFormula e he]
    exact sub_le_sub_left (le_trans (F.restriction e he) b) _
  exact_mod_cast u

end D19.Jet
