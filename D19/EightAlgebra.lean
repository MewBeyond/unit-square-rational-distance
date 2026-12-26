import D19.EightProfiles
import D19.NoRoot

/-! Computations for the extremal cubic and quartic correspondences.
The real structure, intersection estimates, covering maps and their
divisor interpretations are the geometric input to these calculations. -/
namespace D19.Eight
variable {K : Type*} [Field K]

theorem cubic_ratio {t s q : K} (nz : t≠0)
    (atZero : q*s=t^2) (atInfinity : q=t) : s=t := by
  apply mul_left_cancel₀ nz
  rw [atInfinity,pow_two] at atZero
  exact atZero

def invI (a b c d e : K) := 12*a*e-3*b*d+c^2
def invJ (a b c d e : K) := 72*a*c*e+9*b*c*d-27*a*d^2-27*b^2*e-2*c^3

def disc (a b c d e : K) :=
  256*a^3*e^3-192*a^2*b*d*e^2-128*a^2*c^2*e^2+144*a^2*c*d^2*e-27*a^2*d^4+
  144*a*b^2*c*e^2-6*a*b^2*d^2*e-80*a*b*c^2*d*e+18*a*b*c*d^3+
  16*a*c^4*e-4*a*c^3*d^2-27*b^4*e^2+18*b^3*c*d*e-4*b^3*d^3-
  4*b^2*c^3*e+b^2*c^2*d^2

theorem discriminant (a b c d e : K) :
    27*disc a b c d e=4*(invI a b c d e)^3-(invJ a b c d e)^2 := by
  unfold disc invI invJ
  ring

theorem triple (a b c d e z : K) :
    invI a b (z*c) (z^2*d) (z^3*e)=z^2*invI (z*a) b c d e ∧
    invJ a b (z*c) (z^2*d) (z^3*e)=z^3*invJ (z*a) b c d e := by
  unfold invI invJ
  constructor <;> ring

theorem exact_double (a b : K) {c : K} (nz : c≠0) : invI a b c 0 0 ≠ 0 := by
  simpa [invI] using pow_ne_zero 2 nz

theorem factor (X Y R w : K) (cube : X^3-Y^2=R^3) (unit : w^2+w+1=0) :
    (X-R)*(X-w*R)*(X-w^2*R)=Y^2 := by
  linear_combination cube+(-R*X^2+(w*R^2)*X-(w-1)*R^3)*unit

theorem conic (X R w a b c : K) (unit : w^2+w+1=0)
    (h0 : a^2=X-R) (h1 : b^2=X-w*R) (h2 : c^2=X-w^2*R) :
    a^2+w*b^2+w^2*c^2=0 := by
  rw [h0,h1,h2]
  linear_combination (X-R*(w^2-w+1))*unit

theorem tangent_value {w z : K} (unit : w^2+w+1=0)
    (line : w+w^2*z=0) : z^2-z+1=0 := by
  have eq : z= -w^2 := by
    linear_combination w*line+((1-w)*z)*unit
  rw [eq]
  linear_combination (w^2-w+1)*unit

theorem gaussian (x y : ℚ) (real : x^2-y^2-x+1=0)
    (imag : 2*x*y-y=0) : False := by
  rcases mul_eq_zero.mp (show (2*x-1)*y=0 by linarith) with a|a
  · have f : (2*y)^2-3=0 := by nlinarith
    have ne := NoRoot.no_root (5,[1,0,-3]) (by decide) (2*y)
    norm_num [NoRoot.value] at ne
    exact ne (by linarith)
  · rw [a] at real
    nlinarith [sq_nonneg (2*x-1)]

theorem coeffs [CharZero K] (x y : ℚ) {i : K} (hi : i^2= -1)
    (e : (x:K)+(y:K)*i=0) : x=0 ∧ y=0 := by
  have e' : (x:K)^2+(y:K)^2=0 := by
    linear_combination ((x:K)-(y:K)*i)*e+(y:K)^2*hi
  have z : x^2+y^2=0 := by exact_mod_cast e'
  constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

theorem no_tangent [CharZero K] (x y : ℚ) {i w : K}
    (hi : i^2= -1) (unit : w^2+w+1=0) (line : w+w^2*((x:K)+(y:K)*i)=0) : False := by
  have root := tangent_value unit line
  have z := coeffs (x^2-y^2-x+1) (2*x*y-y) hi (by
    push_cast
    linear_combination root-(y:K)^2*hi)
  exact gaussian x y z.1 z.2

theorem orders :
    8*(2*1+1)=24 ∧ 3*2+1+2+5*(2*1+1)=24 ∧
    (3*1)%3=0 ∧ (3*2)%3=0 ∧ 24-6=18 := by decide

/-- Degree of the map to the conic after cancelling the triple
root and making the cyclic pullback. -/
theorem conic_degree {h d : ℤ} (lo : 0≤h) (hi : h≤1)
    (deg : 4*d=(8-2*(1-h))*(3-2*h)) : h=1 ∧ d=2 := by
  rcases (show h=0 ∨ h=1 by omega) with t|t <;> subst h <;> norm_num at deg ⊢ <;> omega

/-- The remaining geometry has been separated into incidence conditions.
In degree three these are the two column ratios and the diagonal
intersection bound. In degree four these are the conic degree and
the cross ratio of the four images under the double quotient. -/
structure Geometry (V : Visits) (K : Type*) [Field K] where
  mesh : 3≤V.a → V.Tight → Nonempty (V.ArcCount)
  reversal : V.a=4 → V.Tight → V.Pairing
  cubic : V.a=3 → V.Tight → V.spare=0 → V.number 1 1=4 → V.number 2 3=4 →
    ∃ t s q : K, t≠0 ∧ q*s=t^2 ∧ q=t ∧ (s=t → 4*2≤2*3)
  degree : V.a=4 → V.Tight → V.Quartic →
    ∃ d : ℤ, 4*d=(8-2*(1-V.h))*(3-2*V.h)
  quotient : V.a=4 → V.Tight → V.h=1 → V.number 2 2=8 →
    ∃ (x y : ℚ) (i w : K), i^2= -1 ∧ w^2+w+1=0 ∧ w+w^2*((x:K)+(y:K)*i)=0

theorem graph [CharZero K] (V : Visits) (G : Geometry V K) : V.a=1 ∧ V.b=1 := by
  rcases V.reduce G.mesh with answer|⟨tight,ha|ha⟩
  · exact answer
  · obtain ⟨spare,_,e1,e2⟩ := V.cubic ha
    obtain ⟨t,s,q,nz,c,d,b⟩ := G.cubic ha tight spare e1 e2
    exact (show ¬ 4*2≤2*3 by decide) (b (cubic_ratio nz c d)) |>.elim
  · have q := V.quartic ha (G.reversal ha tight)
    obtain ⟨d,deg⟩ := G.degree ha tight q
    have hi : V.h≤1 := by rcases q with ⟨_,⟨e,_⟩|⟨e,_⟩⟩ <;> omega
    obtain ⟨e,_⟩ := conic_degree V.genus hi deg
    have n : V.number 2 2=8 := by rcases q with ⟨_,⟨_,f⟩|⟨f,_⟩⟩ <;> omega
    obtain ⟨x,y,_,_,i,w,u⟩ := G.quotient ha tight e n
    exact (no_tangent x y i w u).elim

end D19.Eight
