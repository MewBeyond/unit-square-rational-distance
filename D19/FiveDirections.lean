import D19.QuinticGrid
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The direction surface for two square classes and the degree-seven
coefficient test. The explicit matrices and their ranks are computed
separately by quintic_single.py. -/
namespace D19.Five

section Directions
variable {K : Type*} [Field K]

theorem inverse {P Q s t : K} (p : P^2*s=t) (q : Q^2*(s-1)=t-1) :
    (Q^2-P^2)*s=Q^2-1 ∧ (Q^2-P^2)*t=P^2*(Q^2-1) := by
  constructor
  · linear_combination q-p
  · linear_combination P^2*q-Q^2*p

theorem directions {s t r w : K} (hr : r≠0) (hw : w≠0)
    (first : r^2=s*t) (second : w^2=(s-1)*(t-1)) :
    (t/r)^2*s=t ∧ ((t-1)/w)^2*(s-1)=t-1 := by
  constructor
  · field_simp
    linear_combination -t*first
  · field_simp
    linear_combination -(t-1)*second

theorem conic (z T : K) :
    let D := z+(1-z)*T^2
    let W := z+(1-z)*T
    z*(D-2*W)^2+(1-z)*(D-2*T*W)^2=D^2 := by
  dsimp
  ring

theorem bottom {i : K} (hi : i^2= -1) :
    (-i)*i^2+(1+i)*(-i)=1 ∧ (1-i)*i+i*i^2=1 := by
  constructor
  · linear_combination (-i-1)*hi
  · linear_combination (i-1)*hi

theorem eigenspace {a b c : K} (comm : a*c=c*b) (ns : ∀ x : K, x^2≠a*b) :
    c=0 := by
  by_contra h
  have he : a=b := mul_right_cancel₀ h (comm.trans (mul_comm _ _))
  exact ns a (by rw [he]; ring)

theorem rotation {i x c : K} (nz : i*x≠0) [CharZero K]
    (one : c=x) (two : -i*c=i*x) : False := by
  rw [one] at two
  exact nz (by linear_combination -two/2)

end Directions

theorem corner_count {m n a b c d e : ℕ}
    (p : 2*e+m=5) (q : 2*2+n=5)
    (sum : a+b+c+d+5=2*(2+e))
    (row : a+b≤e ∧ c+d≤e) (col : a+c≤2 ∧ b+d≤2)
    (order : b≤a ∧ c≤a ∧ d≤a) :
    n=1 ∧ ((m=3 ∧ e=1 ∧ a=1 ∧ b+c+d=0) ∨
      (m=1 ∧ e=2 ∧ ((a=1 ∧ b+c+d=2) ∨ (a=2 ∧ b+c=0 ∧ d=1)))) := by omega

section Elimination
abbrev Row (n : ℕ) := Fin n → ℚ

variable {n : ℕ}

def evaluation (v : Row n) : Row n →ₗ[ℚ] ℚ where
  toFun w := ∑ j, w j*v j
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' a b := by simp [mul_assoc,Finset.mul_sum]

noncomputable def rank (A : Set (Row n)) := Module.finrank ℚ (Submodule.span ℚ A)

theorem linear_test {A : Set (Row n)} {v w : Row n}
    (zero : ∀ u∈A, evaluation v u=0)
    (certificate : rank A=n ∨ rank A=rank (insert w A)) :
    evaluation v w=0 := by
  have incl : Submodule.span ℚ A ≤ LinearMap.ker (evaluation v) :=
    Submodule.span_le.mpr (fun _ h => LinearMap.mem_ker.mpr (zero _ h))
  apply LinearMap.mem_ker.mp
  apply incl
  unfold rank at certificate
  rcases certificate with e|e
  · rw [Submodule.eq_top_of_finrank_eq (S:=Submodule.span ℚ A)
      (by rw [Module.finrank_pi,Fintype.card_fin]; exact e)]
    exact Submodule.mem_top
  · rw [Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.subset_insert w A)) e]
    exact Submodule.subset_span (Set.mem_insert _ _)

/-- In a full system use the pure power of a nonzero coordinate.
In the remaining system use the product of two excluded corner values. -/
structure Certificate (n : ℕ) where
  rows : Set (Row n)
  point : Row n
  test : Row n
  vanish : ∀ u∈rows, evaluation point u=0
  input :
    (rank rows=n ∧ ∃ x : ℚ, x≠0 ∧ evaluation point test=x^7) ∨
    (n=330 ∧ rank rows=291 ∧ rank (insert test rows)=291 ∧
      ∃ x y : ℚ, x≠0 ∧ y≠0 ∧ evaluation point test=x*y^6)

theorem rule (C : Certificate n) : False := by
  rcases C.input with ⟨h,x,hx,w⟩|⟨_,h,k,x,y,hx,hy,w⟩
  · exact pow_ne_zero 7 hx (w.symm.trans (linear_test C.vanish (Or.inl h)))
  · exact mul_ne_zero hx (pow_ne_zero 6 hy)
      (w.symm.trans (linear_test C.vanish (Or.inr (h.trans k.symm))))

end Elimination
end D19.Five
