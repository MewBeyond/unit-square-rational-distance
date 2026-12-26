import D19.SimplexMoments

/-! The exact moment lower bound for the two flags in jet orders 1 to 82.
Only integer divisions are used for the harmonic sum certificate. -/
noncomputable section
namespace D19.Jet
open Simplex Finset

abbrev Level := Fin 82
abbrev Slot := Bool × Level
abbrev Index := Option Slot

def order (j : Level) := j.val+1
def c (j : Level) : ℝ := 1/(order j : ℝ)
def harmonic := ∑ j : Level, c j
def harmonic₂ := ∑ j : Level, c j^2

def cX : Index → ℝ
  | none => 0
  | some (_,j) => c j
def cY : Index → ℝ
  | none => 0
  | some (true,j) => c j
  | some (false,j) => -c j

theorem constants :
    dim Index=165 ∧ (∑ i, cX i)=2*harmonic ∧ (∑ i, cY i)=0 ∧
    (∑ i, (cX i)^2)=2*harmonic₂ ∧ (∑ i, (cY i)^2)=2*harmonic₂ := by
  constructor
  · norm_num [dim,Index,Slot,Level,Fintype.card_option,Fintype.card_prod]
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,cX,cY,neg_sq,
    sum_neg_distrib,harmonic,harmonic₂]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem rounding :
    (∑ j : Level, 1000000/order j)=4989990 ∧
    (∑ j : Level, (1000000/(order j)^2+1))=1632861 ∧
    (∑ j : Level, order j)=3403 := by
  decide +kernel

theorem harmonic_bounds :
    4989/1000 ≤ harmonic ∧ harmonic₂ ≤ 1633/1000 := by
  constructor
  · have h : ((∑ j : Level, 1000000/order j : ℕ) : ℝ) ≤ 1000000*harmonic := by
      unfold harmonic
      rw [Nat.cast_sum,mul_sum]
      apply sum_le_sum
      intro j _
      have p : 0 < (order j : ℝ) := by unfold order; positivity
      unfold c
      rw [← mul_div_assoc,mul_one,le_div_iff₀ p]
      exact_mod_cast Nat.div_mul_le_self 1000000 (order j)
    rw [rounding.1] at h
    norm_num at h
    linarith
  · have h : 1000000*harmonic₂ ≤ ((∑ j : Level, (1000000/(order j)^2+1) : ℕ) : ℝ) := by
      unfold harmonic₂
      rw [Nat.cast_sum,mul_sum]
      apply sum_le_sum
      intro j _
      have p : 0 < (order j)^2 := by unfold order; positivity
      have p' : 0 < (order j : ℝ)^2 := by exact_mod_cast p
      unfold c
      rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ p']
      exact_mod_cast (show 1000000 ≤ (1000000/(order j)^2+1)*(order j)^2 from by
          have k := Nat.mod_lt 1000000 p
          have d := Nat.div_add_mod 1000000 ((order j)^2)
          rw [add_mul,one_mul,mul_comm]
          omega)
    rw [rounding.2.1] at h
    norm_num at h
    linarith

theorem harmonic_upper : harmonic ≤ 5 := by
  have bound : 1000000*harmonic ≤
      ((∑ j : Level, (1000000/order j+1) : ℕ) : ℝ) := by
    unfold harmonic
    rw [Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro j _
    have p : 0 < order j := by unfold order; positivity
    have p' : 0 < (order j : ℝ) := by exact_mod_cast p
    unfold c
    rw [← mul_div_assoc,mul_one,div_le_iff₀ p']
    exact_mod_cast (show 1000000 ≤ (1000000/order j+1)*order j from by
      have k := Nat.mod_lt 1000000 p
      have d := Nat.div_add_mod 1000000 (order j)
      rw [add_mul,one_mul,mul_comm]
      omega)
  rw [sum_add_distrib,rounding.1,sum_const,card_univ,Fintype.card_fin] at bound
  norm_num at bound
  linarith

theorem first_moment (t : ℕ) :
    ∑ a ∈ points Index t, lin cX a ≤ 61/1000 * count Index t * (t:ℝ) := by
  have h : 165*(∑ a ∈ points Index t, lin cX a) =
      2*harmonic*(count Index t*t) := by
    unfold lin
    rw [sum_comm,mul_sum]
    rw [← constants.2.1,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum,mul_left_comm]
    have b := first_total t i
    rw [constants.1] at b
    rw [← b]
    rfl
  have pos := mul_nonneg (count_pos (none : Index) t).le (Nat.cast_nonneg (α:=ℝ) t)
  linarith only [h,pos,mul_le_mul_of_nonneg_right harmonic_upper pos]

theorem gap : 57/1000000*(165*166) ≤ 4*harmonic^2-60*harmonic₂ := by
  obtain ⟨h,q⟩ := harmonic_bounds
  nlinarith [sq_nonneg (harmonic-4989/1000)]

def Q (x y : ℝ) := x^2-31*y^2
def value (a : Index → ℕ) := Q (lin cX a) (lin cY a)

theorem exact_moment (t : ℕ) :
    165*166*(∑ a ∈ points Index t, value a) =
    count Index t * (t*((t:ℝ)-1)*(4*harmonic^2-60*harmonic₂) -
      60*harmonic₂*166*t) := by
  obtain ⟨d,x,y,x₂,y₂⟩ := constants
  have hx := moment t cX
  have hy := moment t cY
  rw [d,x,x₂] at hx
  rw [d,y,y₂] at hy
  unfold value Q
  rw [sum_sub_distrib,← mul_sum]
  linear_combination hx - 31*hy

theorem positive_moment {t : ℕ} (ht : 100000000000000 ≤ t) :
    56/1000000*count Index t*(t:ℝ)^2 ≤ ∑ a ∈ points Index t, value a := by
  have u : (100000000000000:ℝ) ≤ t := by exact_mod_cast ht
  have p := count_pos (none : Index) t
  have a := mul_le_mul_of_nonneg_left gap
    (show 0 ≤ (t:ℝ)*(t-1) from mul_nonneg (by positivity) (by linarith))
  have b := mul_le_mul_of_nonneg_right harmonic_bounds.2 (Nat.cast_nonneg (α:=ℝ) t)
  have w := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) t)
  have lower : 165*166*(56/1000000)*(t:ℝ)^2 ≤
      t*((t:ℝ)-1)*(4*harmonic^2-60*harmonic₂) - 60*harmonic₂*166*t := by
    linarith
  linarith only [mul_le_mul_of_nonneg_left lower p.le,exact_moment t]

end D19.Jet
