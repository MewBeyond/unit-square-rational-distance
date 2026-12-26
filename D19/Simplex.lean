import D19.Base
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option

/-! Integer compositions with a slack coordinate. The same unit shift gives
the second moments and a bound for the boundary layer. -/

noncomputable section
namespace D19.Simplex

open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def points (I : Type) [Fintype I] [DecidableEq I] (t : ℕ) : Finset (I → ℕ) :=
  (Fintype.piFinset fun _ : I => range (t+1)).filter (fun a => ∑ i, a i = t)

@[simp] theorem mem {a : I → ℕ} {t : ℕ} : a ∈ points I t ↔ ∑ i, a i = t := by
  simp only [points, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
  exact ⟨And.right,fun h => ⟨fun i => h ▸ single_le_sum (f:=a)
    (fun _ _ => Nat.zero_le _) (mem_univ i),h⟩⟩

def count (I : Type) [Fintype I] [DecidableEq I] (t : ℕ) : ℝ := (points I t).card
def dim (I : Type) [Fintype I] : ℝ := Fintype.card I

theorem total (t : ℕ) {a : I → ℕ} (ha : a ∈ points I t) :
    ∑ i, (a i : ℝ) = t := by rw [← Nat.cast_sum,mem.mp ha]


theorem count_pos (i : I) (t : ℕ) : 0 < count I t := by
  have h : (fun x => if x = i then t else 0) ∈ points I t := by simp
  unfold count
  exact_mod_cast (card_pos.mpr ⟨_,h⟩ : 0 < (points I t).card)

def up (i : I) (a : I → ℕ) (x : I) := a x + if x=i then 1 else 0

omit [Fintype I] in
@[simp] theorem up_self (i : I) (a : I → ℕ) : up i a i = a i+1 := by simp [up]
omit [Fintype I] in
@[simp] theorem up_other {i j : I} (h : i ≠ j) (a : I → ℕ) : up i a j = a j := by
  simp [up,h.symm]

theorem up_sum (i : I) (a : I → ℕ) : ∑ x, up i a x = (∑ x, a x)+1 := by
  simp [up, sum_add_distrib]

theorem raise (t : ℕ) (i : I) (f : (I → ℕ) → ℝ) (z : ∀ a, a i=0 → f a=0) :
    ∑ a ∈ points I (t+1), f a = ∑ a ∈ points I t, f (up i a) := by
  have restrict : ∑ a ∈ points I (t+1), f a =
      ∑ a ∈ (points I (t+1)).filter (fun a => 0 < a i), f a := by
    rw [sum_filter]
    apply sum_congr rfl
    intro a _
    split
    · rfl
    · exact z a (by omega)
  rw [restrict]
  symm
  refine sum_bij (fun a _ => up i a) ?_ ?_ ?_ (by intros; rfl)
  · intro a ha
    simp [up_sum,mem.mp ha]
  · intro a _ b _ eq
    funext x
    exact Nat.add_right_cancel (show up i a x = up i b x from congrFun eq x)
  · intro b hb
    obtain ⟨hs,hb⟩ := mem_filter.mp hb
    let a := fun x => b x - if x=i then 1 else 0
    have e : up i a = b := by
      funext x
      unfold up a
      exact Nat.sub_add_cancel (by split <;> subst_vars <;> omega)
    refine ⟨a,mem.mpr ?_,e⟩
    have h := mem.mp hs
    rw [← e,up_sum] at h
    omega

/-- Discrete integration by parts in any two distinct coordinates. -/
theorem shift (t : ℕ) {i j : I} (ij : i ≠ j)
    (F : ℕ → ℝ) (z : F 0=0) :
    ∑ a ∈ points I t, F (a i) =
    ∑ a ∈ points I t, (F (a i+1)-F (a i))*(a j : ℝ) := by
  have h : ∑ a ∈ points I t, F (a i)*((a j : ℝ)+1) =
           ∑ a ∈ points I t, F (a i+1)*(a j : ℝ) := by
    cases t with
    | zero =>
      apply sum_congr rfl
      intro a ha
      have small (k : I) : a k = 0 := by
        have l := single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ k)
        rw [mem.mp ha] at l
        omega
      simp [small,z]
    | succ t =>
      rw [raise t i _ (by intro a e; simp [e,z]),raise t j _ (by intro a e; simp [e])]
      simp [up_other ij,up_other ij.symm]
  simp only [mul_add,mul_one,sum_add_distrib] at h
  simp only [sub_mul,sum_sub_distrib]
  linarith

def first (t : ℕ) (i : I) := ∑ a ∈ points I t, (a i : ℝ)
def second (t : ℕ) (i j : I) := ∑ a ∈ points I t, (a i : ℝ)*(a j : ℝ)

theorem first_eq (t : ℕ) (i j : I) : first t i = first t j := by
  by_cases h : i=j
  · rw [h]
  simpa [first] using shift t h (fun n => (n : ℝ)) (by simp)

theorem first_total (t : ℕ) (i : I) :
    dim I*first t i = count I t*t := by
  calc
    _ = ∑ j : I, first t i := by simp [dim]
    _ = ∑ j : I, first t j := sum_congr rfl fun j _ => first_eq t i j
    _ = _ := by
      unfold first
      rw [sum_comm]
      calc
        _ = ∑ _a ∈ points I t, (t : ℝ) := sum_congr rfl fun _ ha => total t ha
        _ = _ := by simp [count]

theorem second_total (t : ℕ) (i : I) : ∑ j, second t i j = first t i*t := by
  unfold second first
  rw [sum_comm,sum_mul]
  exact sum_congr rfl fun _ ha => by rw [← mul_sum,total t ha]

theorem two_second (t : ℕ) {i j : I} (ij : i ≠ j) :
    second t i i - first t i = 2*second t i j := by
  have h := shift t ij (fun n => (n : ℝ)*n-n) (by norm_num)
  unfold first second
  rw [← sum_sub_distrib,h,mul_sum]
  apply sum_congr rfl
  intro a _
  push_cast
  ring

theorem diagonal (t : ℕ) (i : I) :
    (dim I+1)*second t i i = (2*t+dim I-1)*first t i := by
  have e : ∑ j : I, 2*second t i j =
      ∑ j : I, ((second t i i-first t i) +
        if j=i then second t i i + first t i else 0) := by
    apply sum_congr rfl
    intro j _
    split
    · subst j; ring
    · rw [add_zero,two_second t (i:=i) (j:=j) (Ne.symm ‹j ≠ i›)]
  rw [← mul_sum,second_total,sum_add_distrib] at e
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true] at e
  unfold dim
  linarith

/-- The second moment matrix of a uniform weak composition. -/
theorem matrix (t : ℕ) (i j : I) :
    dim I*(dim I+1)*second t i j =
    count I t*(t*((t:ℝ)-1) + if j=i then t*(t+dim I) else 0) := by
  have d := congrArg (fun z => dim I*z) (diagonal t i)
  have f := first_total t i
  split
  · subst j
    dsimp only at d
    linear_combination d + (2*t+dim I-1)*f
  · have a := two_second t (i:=i) (j:=j) (Ne.symm ‹j ≠ i›)
    dsimp only at d
    linear_combination d/2 - dim I*(dim I+1)/2*a + ((t:ℝ)-1)*f

end D19.Simplex
