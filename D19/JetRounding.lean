import D19.JetBoxes
import D19.JetMoment

/-! From the numerical flag on the blown-up four-centre resolution to a
strictly positive sum on the exponent vectors. -/
noncomputable section
namespace D19.Jet
open Simplex Boxes Finset

def wt (p : ℕ) (i : Slot) := order i.2*p^order i.2
def twist (p : ℕ) := 10000000000*p^82
def budget (p : ℕ) := 10000*twist p
def top (p : ℕ) := budget p + slack (wt p)

theorem positive {p : ℕ} (hp : 0 < p) (i : Slot) : 0 < wt p i := by
  unfold wt order
  positivity

theorem scales {p : ℕ} (hp : 0 < p) :
    10000000 ≤ twist p ∧ 100000000000000 ≤ top p ∧
    10000*twist p ≤ top p ∧ 10000000000*slack (wt p) ≤ top p := by
  have e : slack (wt p) ≤ ∑ i : Slot, order i.2*p^82 := by
    apply sum_le_sum
    intro i _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by unfold order; omega))
  rw [← sum_mul,Fintype.sum_prod_type,Fintype.sum_bool] at e
  dsimp only at e
  rw [rounding.2.2] at e
  have lo : 0 < p^82 := by positivity
  unfold top budget twist
  omega

def ground (w e : Slot → ℕ) : Index → ℕ
  | none => 0
  | some i => w i*e i

theorem coefficients (d : Index → ℝ) (hd : d=cX ∨ d=cY) :
    d none=0 ∧ ∀ i, |d i| ≤ 1 := by
  have c1 (j : Level) : |c j| ≤ 1 := by
    have b : (1:ℝ) ≤ order j := by unfold order; norm_num
    unfold c
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by linarith : (0:ℝ)<order j)]
    linarith
  rcases hd with rfl | rfl <;> refine ⟨rfl,?_⟩ <;>
    rintro (_|⟨_|_,j⟩) <;> simp [cX,cY,c1]

theorem lin_abs (d : Index → ℝ) (hd : d=cX ∨ d=cY) (a : Index → ℕ) :
    |lin d a| ≤ ((∑ i, a i : ℕ) : ℝ) := by
  unfold lin
  rw [Nat.cast_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro i _
  have e : |(a i:ℝ)|=(a i:ℝ) := abs_of_nonneg (by positivity)
  rw [abs_mul,e]
  simpa using mul_le_mul_of_nonneg_right ((coefficients d hd).2 i) (Nat.cast_nonneg (α:=ℝ) (a i))

theorem compare (w : Slot → ℕ) (pos : ∀ i, 0 < w i) (a : Index → ℕ) (d : Index → ℝ) (hd : d=cX ∨ d=cY) :
    |lin d a - lin d (ground w (code w a))| ≤ (slack w : ℝ) := by
  obtain ⟨z,coef⟩ := coefficients d hd
  unfold lin slack
  rw [← sum_sub_distrib,Fintype.sum_option,z,zero_mul,zero_mul,sub_zero,zero_add,Nat.cast_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro i _
  rw [← mul_sub,abs_mul]
  have e : (a (some i) : ℝ) - ground w (code w a) (some i) = rems w a i := by
    rw [sub_eq_iff_eq_add']
    exact_mod_cast (Nat.div_add_mod (a (some i)) (w i)).symm
  have er : |(rems w a i:ℝ)|=(rems w a i:ℝ) := abs_of_nonneg (by positivity)
  rw [e,er]
  have nz := coef (some i)
  have bd : (rems w a i : ℝ) ≤ w i := by
    exact_mod_cast (Nat.mod_lt (a (some i)) (pos i)).le
  simpa using mul_le_mul nz bd (Nat.cast_nonneg _) (by norm_num)

theorem square_error {T s u v : ℝ} (hu : |u| ≤ T) (hv : |v| ≤ T)
    (h : |u-v| ≤ s) : |u^2-v^2| ≤ 2*s*T := by
  rw [sq_sub_sq,abs_mul]
  have e : |u+v| ≤ 2*T := by linarith only [abs_add_le u v, hu,hv]
  rw [show 2*s*T=s*(2*T) by ring]
  rw [mul_comm |u+v|]
  exact mul_le_mul h e (abs_nonneg _) ((abs_nonneg _).trans h)

def rr (l x y : ℝ) := 6+(x-4*l)^2-31*y^2-2*(x-4*l)+20*y

def lower (p : ℕ) (e : Slot → ℕ) :=
  rr (twist p) (lin cX (ground (wt p) e)) (lin cY (ground (wt p) e)) - 98*(twist p:ℝ)^2

theorem numerical {l T s x y X Y : ℝ}
    (l0 : 10000000 ≤ l) (lT : 10000*l ≤ T) (sT : 10000000000*s ≤ T)
    (hX : |X| ≤ T) (hY : |Y| ≤ T) (hx : |x| ≤ T) (hy : |y| ≤ T)
    (ex : |X-x| ≤ s) (ey : |Y-y| ≤ s) :
    Q X Y - 2*T^2/1000000 - 8*l*X ≤ rr l x y - 98*l^2 := by
  have e := (abs_le.mp (square_error hX hx ex)).2
  have f := (abs_le.mp (square_error hY hy ey)).1
  have lp : 0 ≤ l := by linarith
  have tp : 0 ≤ T := by linarith
  have ul := mul_le_mul_of_nonneg_right lT lp
  have ut := mul_le_mul_of_nonneg_right lT tp
  have st := mul_le_mul_of_nonneg_right sT tp
  have lt := mul_le_mul_of_nonneg_right l0 tp
  have c₁ := (abs_le.mp hx).2
  have c₂ := (abs_le.mp hy).1
  have hlx := mul_le_mul_of_nonneg_left (abs_le.mp ex).1 lp
  have sl := mul_le_mul_of_nonneg_right sT lp
  unfold Q rr
  linarith

end D19.Jet
