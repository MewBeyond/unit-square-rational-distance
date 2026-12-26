import D19.Octic

/-! Local polynomial identities and the rational-root exclusions used for
the three nets of quadrics and the hyperplane pencils. -/
namespace D19.Octic
open NoRoot

def extra : List Witness := [
  (3,[1,-2,-1]),
  (3,[1,0,-2]),
  (3,[1,0,1]),
  (3,[1,0,20,0,-210,0,-92,0,3481]),
  (3,[1,2,-1]),
  (3,[107,-466,467,44,-131,14,5]),
  (11,[49,0,-780,0,3918,0,4,0,9]),
  (13,[2,-4,1]),
  (13,[2,0,-1]),
  (13,[2,0,1]),
  (13,[2,4,1]),
  (13,[1600,0,127296,0,-245904,0,182880,0,-61476,0,7956,0,25])]

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem checked : extra.all valid=true := by decide +kernel

theorem nonvanishing (w : Witness) (hw : w∈extra) (x : ℚ) :
    value x 1 w.2≠0 := no_root w (List.all_eq_true.mp checked w hw) x

variable {K : Type*} [Field K]

def F3 (b c d t : K) :=
  2*t^4-2*t^2*(b^2+c^2)+b^4+c^4-2*d^2*(b^2+c^2)+2*d^4

theorem base_equation (a b c d t : K) (p : eliminated a b c d t) :
    F3 b c d t = 0 := by
  unfold eliminated normCoord at p
  unfold F3
  linear_combination p.2 - 2*(a^2-d^2)*p.1

theorem first (b c d t : K) :
    -2*(d*(b+c)-t*(b-c))^2 + (2*t*d-b^2+c^2)^2 + 2*(t^2-b*c-d^2)^2 = F3 b c d t := by
  unfold F3; ring

theorem second (b c d t : K) :
    2*((t-d)*(b+c))^2 - (2*t*d-(b+c)^2)^2 +
      2*(t^2-b^2-b*c-c^2+d^2)^2 = F3 b c d t := by
  unfold F3; ring

theorem third (a b c d t : K) (p : eliminated a b c d t) :
    (2*a*d+2*b*c+b^2+c^2)^2 - 2*((a+d)*(b+c))^2 - (2*t^2-b^2-c^2)^2 = 0 := by
  have e := base_equation a b c d t p
  unfold F3 at e
  unfold eliminated at p
  linear_combination -2*e + (4*d^2-2*(b+c)^2)*p.1

theorem first_parameter (x y z u : K) (h : -2*x^2+y^2+2*z^2=0)
    (a : u*(2*x+2*z)=y) (ne : 2*x+2*z≠0) :
    (1+2*u^2)*y=4*u*x ∧ (1+2*u^2)*z=(1-2*u^2)*x := by
  constructor
  · apply mul_right_cancel₀ ne
    linear_combination 2*u*h + (2*u*y-2*x-2*z)*a
  · apply mul_right_cancel₀ ne
    linear_combination h + (2*u*x+2*u*z+y)*a

theorem second_parameter (x y z u : K) (h : 2*x^2-y^2+2*z^2=0)
    (a : u*(x+y+z)=z-x) (ne : x+y+z≠0) :
    2*(1+u^2)*x=(1-2*u-u^2)*y ∧ 2*(1+u^2)*z=(1+2*u-u^2)*y := by
  constructor
  · apply mul_right_cancel₀ ne
    linear_combination (1-u)*h + (2*u*x+u*y+y+2*z)*a
  · apply mul_right_cancel₀ ne
    linear_combination (1+u)*h + (2*u*z+u*y-y-2*x)*a

theorem doubled (b c d : K) :
    F3 b c d (-(b+d))=(b^2+2*b*d-c^2+2*d^2)^2 ∧
    F3 b c d (-(c+d))=(b^2-c^2-2*c*d-2*d^2)^2 ∧
    F3 b c d (d-c)=(b^2-c^2+2*c*d-2*d^2)^2 := by
  unfold F3
  refine ⟨?_,?_,?_⟩ <;> ring

theorem unramified_test {odd m : ℤ} (h : 8≤odd)
    (sum : odd≤m+2) (cap : m≤4) : False := by omega

theorem even_Q_degree {d : ℤ} (e : 4∣d) (low : 8≤d) (excluded : d≠8) :
    12≤d := by omega

def Certified : Prop :=
  report 0 0=(128,79,37,true) ∧ report (-2) 0=(128,0,0,true) ∧
  report 0 (-2)=(128,16,0,true) ∧ report (-2) 2=(128,0,0,true) ∧
  report (-2) (-2)=(128,0,0,true) ∧
  (∀ w ∈ extra, ∀ x : ℚ, value x 1 w.2≠0) ∧
  (∀ h g : ℤ, 0≤h → RH g h 2 8 → 3≤g) ∧
  (∀ b g : ℤ, 5≤b → RH g 0 8 b → 3≤g)

theorem certified : Certified := ⟨A,B,C,D,E,nonvanishing,
  fun _ _ => branch8, fun _ _ => branch6⟩

end D19.Octic
