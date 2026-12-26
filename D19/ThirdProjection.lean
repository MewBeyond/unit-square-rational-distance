import D19.ThirdCritical
import D19.QuarticCases
import D19.EightAlgebra

/-! Slot enumeration, normal forms and the terminal obstructions for
the two plane degrees left by the degree-three projection test. -/
namespace D19.Third
open QuarticCases (sumset single pair opposite compatible)
open Picard (inertia)

-- Bits here record the four finite labels. The mask 15 denotes infinity.
def slots : List ℕ := [1,2,4,8,15,3,5,6,9,10,12]

def finiteMask (i : ℕ) : ℕ := if i==15 then 0 else i

def vertex (i j : ℕ) := (List.range 4).all fun k =>
  ((finiteMask i ^^^ finiteMask j).testBit k) ||
    (sumset i j).any fun g => g == inertia (3-k) || (g ^^^ inertia k) == inertia (3-k)

def allowed (i j : ℕ) :=
  if i==15 || j==15 then opposite (i ^^^ j)
  else compatible i j && ((single i && single j && !(opposite (i ^^^ j))) ||
    (pair i && pair j && (i ^^^ j) == 15))

theorem table : slots.all (fun i => slots.all (fun j =>
    i==j || !(vertex i j && (i==15 || j==15 || compatible i j)) || allowed i j))=true :=
  by decide +kernel

theorem full {p ram : ℤ} (few : p≤1) (total : 5-p≤ram) (limit : ram≤4) :
    p=1 ∧ ram=4 := by omega

theorem degree {e : ℕ} (lo : 0<e) (hi : e≤4) (div : 4 ∣ 3*e) : e=4 := by omega

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem base_zero {x : K} {n : ℕ} (h : x^n=0) : x=0 := by
  by_contra h'
  exact pow_ne_zero n h' h

omit [CharZero K] in
theorem normal {a b c r : K} (h : r^2*(1-2*a+2*c)=1)
    (constant : b=r*c) (sign : 1-b=r*(1-a) ∨ 1-b= -r*(1-a)) :
    (r=1 ∧ a=b ∧ b=c) ∨
    (4*r^2*a=3*r^2+2*r-1 ∧ 4*r^2*c=(r+1)^2 ∧ 4*r*b=(r+1)^2) := by
  rcases sign with u|u
  · have e : (r-1)^2=0 := by linear_combination -h-2*r*u-2*r*constant
    have t := sub_eq_zero.mp (base_zero e)
    left
    subst r
    exact ⟨rfl,by linear_combination u,by simpa using constant⟩
  · right
    have e : 4*r^2*c=(r+1)^2 := by linear_combination h-2*r*u-2*r*constant
    refine ⟨?_,e,?_⟩
    · linear_combination e-2*h
    · linear_combination 4*r*constant+e

def cubic (r z t : K) :=
  t*(4*r^2*t-3*r^2-2*r+1)^2-z*(4*r*t-(r+1)^2)^2

omit [CharZero K] in
theorem marked (r t : K) :
    cubic r 1 t=(t-1)*(4*r^2*t-(r+1)^2)^2 := by
  unfold cubic
  ring

omit [CharZero K] in
theorem drops {r : K} (e : r^2=1) (z t : K) :
    cubic r z t=(t-z)*(4*r*t-(r+1)^2)^2 := by
  have eq : 4*r^2*t-3*r^2-2*r+1=r*(4*r*t-(r+1)^2) := by
    linear_combination (r-1)*e
  unfold cubic
  rw [eq,mul_pow,e]
  ring

theorem gcd_root {i : K} (hi : i^2= -1) (x y : ℚ)
    (r : K) (rep : r=(x:K)+i*y) (nz : r≠0)
    (g : r^8*(r^2-1)^8*(3*r^2+1)^2=0) : r^2=1 := by
  rcases mul_eq_zero.mp g with a|a
  · exact sub_eq_zero.mp (base_zero
      ((mul_eq_zero.mp a).resolve_left (pow_ne_zero _ nz)))
  have h := base_zero a
  have e : (↑(3*(x^2-y^2)+1:ℚ):K)+i*(↑(6*x*y:ℚ):K)=0 := by
    rw [rep] at h
    push_cast
    linear_combination h-3*(y:K)^2*hi
  obtain ⟨p,q⟩ := BranchCubic.split hi _ _ e
  rcases mul_eq_zero.mp (show x*y=0 by linarith) with v|v
  · rw [v] at p
    exact (Eight.gaussian (1/2) (3*y/2) (by nlinarith) (by ring)).elim
  · rw [v] at p
    nlinarith [sq_nonneg x]

theorem opposite_sextic {a b h u v k : K} (nz : h≠0)
    (x : -4*a= -4*u) (y : 6*a^2+h=6*u^2+k)
    (z : -4*a^3-4*b*h= -4*u^3-4*v*k) : a=u ∧ b=v ∧ h=k := by
  have e : a=u := by linear_combination -x/4
  rw [← e] at y z
  have f : h=k := by linear_combination y
  rw [← f] at z
  exact ⟨e,mul_left_cancel₀ nz (by linear_combination -z/4),f⟩

theorem caseC (d : ℚ) :
    (256*d^2-32*d-1)*(256*d^2+32*d-1)*(65536*d^4+1536*d^2+1)≠0 := by
  apply mul_ne_zero
  · apply mul_ne_zero
    · intro e
      exact Rational.no_sqrt_two (16*d-1) (by linarith)
    · intro e
      exact Rational.no_sqrt_two (16*d+1) (by linarith)
  · have : 0<65536*d^4+1536*d^2+1 := by positivity
    exact ne_of_gt this

theorem caseB {a b c d : ℚ} (nz : d≠0) (h : a-d=0) (k : c^2-8*b*d=0)
    (u : (16*b-1)*c=0) (v : (16*b-1)*(16*b-32*d+1)=0) :
    (a=2*c^2 ∧ b=1/16 ∧ d=2*c^2) ∨ (a=1/32 ∧ b=0 ∧ c=0 ∧ d=1/32) := by
  by_cases e : 16*b-1=0
  · have eq : b=1/16 := by linarith
    rw [eq] at k
    exact Or.inl ⟨by linarith,eq,by linarith⟩
  have z := (mul_eq_zero.mp u).resolve_left e
  have r := (mul_eq_zero.mp v).resolve_left e
  have bh : b*d=0 := by rw [z] at k; linarith
  have be := (mul_eq_zero.mp bh).resolve_right nz
  right
  exact ⟨by linarith,be,z,by linarith⟩

end D19.Third
