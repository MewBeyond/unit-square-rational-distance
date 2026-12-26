import D19.Equations
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Recover a signed coordinate from its values on the sign cube. -/
namespace D19.Cube
open Finset
variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

def dot (p x : ι → K) := ∑ i, p i*x i
def flip (x : ι → K) (i : ι) (j : ι) := if j=i then -x j else x j
def unit (x : ι → K) := ∀ i, x i^2=1
def eps (s : Bool) : K := if s then -1 else 1

omit [CharZero K] in
theorem eps_sq (s : Bool) : (eps s:K)^2=1 := by cases s <;> norm_num [eps]

theorem eps_ne_zero (s : Bool) : (eps s:K)≠0 := by cases s <;> norm_num [eps]

theorem eps_inj : Function.Injective (eps (K:=K)) := by
  rintro (_|_) (_|_) <;> norm_num [eps]

omit [CharZero K] [Fintype ι] in
theorem unit_flip (x : ι → K) (i : ι) (h : unit x) : unit (flip x i) := by
  intro j
  unfold flip
  split <;> simp [h j]

omit [CharZero K] in
theorem flip_dot (p x : ι → K) (i : ι) :
    dot p (flip x i) = dot p x-2*p i*x i := by
  have e (j : ι) : p j*flip x i j=p j*x j-(if j=i then 2*p j*x j else 0) := by
    unfold flip
    split <;> ring
  unfold dot
  simp_rw [e]
  rw [sum_sub_distrib]
  simp

theorem distinct {p : ι → K} (h : ∀ x, unit x → dot p x ^ 2 = 1)
    (i j : ι) (d : i≠j) : p i*p j=0 := by
  let x : ι → K := fun _ => 1
  have hx : unit x := by intro _; simp [x]
  have a := h x hx
  have b := h _ (unit_flip _ i hx)
  have c := h _ (unit_flip _ j hx)
  have e := h _ (unit_flip _ j (unit_flip _ i hx))
  rw [flip_dot] at b c
  rw [flip_dot,flip_dot,show flip x i j=1 by simp [flip,x,Ne.symm d]] at e
  have eq : 8*(p i*p j)=0 := by
    simp only [x,mul_one] at a b c e
    linear_combination e-b-c+a
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)

theorem monomial {p : ι → K} (h : ∀ x, unit x → dot p x ^ 2 = 1) :
    ∃ (i : ι) (s : Bool), ∀ x, dot p x=eps s*x i := by
  have a := h (fun _ => 1) (fun _ => by norm_num)
  have ex : ∃ i, p i ≠ 0 := by
    by_contra! z
    simp [dot,z] at a
  obtain ⟨i,hi⟩ := ex
  have only (x : ι → K) : dot p x=p i*x i := by
    unfold dot
    apply sum_eq_single_of_mem i (mem_univ i)
    intro j _ d
    rw [(mul_eq_zero.mp (distinct h j i d)).resolve_right hi,zero_mul]
  rw [only,mul_one] at a
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show p i^2=(1:K)^2 by simpa using a) with s|s
  · exact ⟨i,false,fun x => by rw [only,s]; rfl⟩
  · exact ⟨i,true,fun x => by rw [only,s]; rfl⟩

/-- Coefficients of the balanced equation, using the order a,d,b,c. -/
def balanced (a d b c t : K) :=
  4*t^4-2*(a^2+d^2+b^2+c^2)*t^2+(a^2-d^2)^2+(b^2-c^2)^2

omit [CharZero K] in
theorem balance (a d b c t : K) :
    2*(normCoord a b t^2+normCoord a c t^2-4*a^2*t^2)-balanced a d b c t=
      (a^2+d^2-b^2-c^2)*(2*t^2+2*(a^2-d^2)+(a^2+d^2-b^2-c^2)) := by
  unfold balanced normCoord
  ring

omit [CharZero K] in
theorem shift (a d b c t l : K) :
    balanced a d b c (t+l)=balanced a d b c l+4*t^4+16*l*t^3+
      (24*l^2-2*(a^2+d^2+b^2+c^2))*t^2+
      (16*l^3-4*(a^2+d^2+b^2+c^2)*l)*t := by
  unfold balanced
  ring

theorem cube_scale {a d b c : K} (eq : a^2=d^2 ∧ a^2=b^2 ∧ a^2=c^2)
    (norm : a^2+d^2+b^2+c^2=4) : a^2=1 ∧ d^2=1 ∧ b^2=1 ∧ c^2=1 := by
  rw [← eq.1,← eq.2.1,← eq.2.2] at norm
  rw [← eq.1,← eq.2.1,← eq.2.2]
  have z : 4*(a^2-1)=0 := by linear_combination norm
  have := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by norm_num))
  exact ⟨this,this,this,this⟩

end D19.Cube
