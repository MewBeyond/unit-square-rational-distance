import D19.Picard

/-! The canonical quartic orbit. A norm identity rules out rational
distance points on its entire plane sextic, including singular points. -/
namespace D19.Sextic

variable {K : Type*} [Field K]

def equation (x y : K) : K :=
  let X := 4*x-2
  let Y := 4*y-2
  2*(X^2-Y^2)^2 - (24-X^2-Y^2)*(8-X^2-Y^2)^2

theorem quadric (u r v w : K) :
    (u*v+r*w)^2-(u*v-r*w)^2-(u*w+r*v)^2+(u*w-r*v)^2=0 := by ring

theorem hyperplane (u r v w : K) :
    let a := u*v+r*w
    let b := u*v-r*w
    let c := u*w+r*v
    let T := 2*u^2*(v+w)^2
    (a^2-b^2+T)^2+(a^2-c^2+T)^2-4*a^2*T =
      (r*(v-w)-u*(v+w))*(r*(v-w)+u*(v+w))*
        (r^2*(v+w)^2-u^2*(5*v^2+14*v*w+5*w^2)) := by
  dsimp
  ring

theorem parametrization {r z : K} (e : r^2+z^2=6) :
    (1+z+r*(1-z))^2-(1+z-r*(1-z))^2 = 4*r*(r^2-5) ∧
    (1+z+r*(1-z))^2-(1-z+r*(1+z))^2 = 4*z*(z^2-5) := by
  constructor
  · linear_combination -4*r*e
  · linear_combination -4*z*e

theorem plane {r z x y : K} (e : r^2+z^2=6) (a : 4*x-2=r*(r^2-5))
    (b : 4*y-2=z*(z^2-5)) : equation x y=0 := by
  have f : (4*x-2)^2+(4*y-2)^2=6+2*r^2*z^2 := by
    rw [a,b]
    linear_combination ((r^2+z^2)^2-3*r^2*z^2-4*(r^2+z^2)+1)*e
  have h : (4*x-2)^2-(4*y-2)^2=(r^2-z^2)*(1-r^2*z^2) := by
    rw [a,b]
    linear_combination (r^2-z^2)*(r^2+z^2-4)*e
  unfold equation
  dsimp
  rw [h,sub_sub,sub_sub 8,f]
  linear_combination 2*(1-r^2*z^2)^2*(r^2+z^2+6)*e

def pair (A B p q : K) : K :=
  ((A+p)-(B+q))^2-4*(A+p+B+q)+4

def norm (a b c d : K) : K :=
  let D := a+b-(c+d)
  let P := 4*a*b
  let Q := 4*c*d
  let E := D^2+P+Q-4*(a+b+c+d)+4
  let L := 2*D-4
  let M := -2*D-4
  (E^2+P*L^2-Q*(M^2+4*P))^2-P*(2*E*L+4*Q*M)^2

theorem pair_product (a b c d : K) :
    pair (a^2+b^2) (c^2+d^2) (2*a*b) (2*c*d) =
    ((a+b+(c+d))^2-2)*((a+b-(c+d))^2-2) := by
  unfold pair; ring

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem four (a b c d : K) :
    norm (a^2) (b^2) (c^2) (d^2) =
    let t := fun (p q : K) => pair (a^2+b^2) (c^2+d^2) (2*a*p) (2*c*q)
    t b d*t b (-d)*(t (-b) d*t (-b) (-d)) := by
  let A := a^2+b^2
  let B := c^2+d^2
  let D := A-B
  let P := 4*a^2*b^2
  let Q := 4*c^2*d^2
  let E := D^2+P+Q-4*(A+B)+4
  let L := 2*D-4
  let M := -2*D-4
  let U := E^2+P*L^2-Q*(M^2+4*P)
  let V := 2*E*L+4*Q*M
  have triple (t : K) (ht : t^2=b^2) :
      pair A B (2*a*t) (2*c*d)*pair A B (2*a*t) (2*c*(-d)) = U+2*a*t*V := by
    have split (z : K) (hz : z^2=d^2) :
        pair A B (2*a*t) (2*c*z) = E+2*a*t*L+2*c*z*(M-4*a*t) := by
      unfold pair
      dsimp [E,P,Q,L,M,D,A,B]
      linear_combination 4*a^2*ht + 4*c^2*hz
    rw [split d rfl,split (-d) (neg_sq d)]
    dsimp [U,V,P,Q]
    linear_combination (4*a^2*(L^2-16*c^2*d^2))*ht
  change norm _ _ _ _ = pair A B (2*a*b) (2*c*d)*pair A B (2*a*b) (2*c*(-d))*
    (pair A B (2*a*(-b)) (2*c*d)*pair A B (2*a*(-b)) (2*c*(-d)))
  rw [triple b rfl,triple (-b) (neg_sq b)]
  have k : a^2+b^2+c^2+d^2 = A+B := by dsimp [A,B]; ring
  unfold norm
  rw [k]
  change U^2-P*V^2=_
  dsimp [P]
  ring

theorem specialization (x y : K) :
    norm (x^2+y^2) ((x-1)^2+y^2) (x^2+(y-1)^2) ((x-1)^2+(y-1)^2)
      = 8*(x-y)^2*(x+y-1)^2*equation x y := by
  let A := x^2+y^2
  let B := (x-1)^2+y^2
  let C := x^2+(y-1)^2
  let D := (x-1)^2+(y-1)^2
  let P := 4*A*B
  let Q := 4*C*D
  let E := (A+B-(C+D))^2+P+Q-4*(A+B+C+D)+4
  let L := 2*(A+B-(C+D))-4
  let M := -2*(A+B-(C+D))-4
  let H := 4*x^4-8*x^3+8*x^2*y^2+x^2-8*x*y^2+3*x+4*y^4-y^2-3*y
  have r : E^2+P*L^2-Q*(M^2+4*P) = -64*(x-y)*(x+y-1)*H := by
    dsimp [E,P,Q,L,M,A,B,C,D,H]; ring
  have s : 2*E*L+4*Q*M = -128*(x-y)*(x+y-1)*(x^2-x+y^2-1) := by
    dsimp [E,P,Q,L,M,A,B,C,D]; ring
  change (E^2+P*L^2-Q*(M^2+4*P))^2-P*(2*E*L+4*Q*M)^2=_
  rw [r,s]
  have aux : 512*(H^2-4*P*(x^2-x+y^2-1)^2) = equation x y := by
    dsimp [H,P,A,B,equation]; ring
  rw [←aux]
  ring

theorem no_pair (a b c d : ℚ) :
    pair (a^2+b^2) (c^2+d^2) (2*a*b) (2*c*d) ≠ 0 := by
  rw [pair_product]
  exact mul_ne_zero (sub_ne_zero.mpr (Rational.no_sqrt_two _))
    (sub_ne_zero.mpr (Rational.no_sqrt_two _))

theorem no_rational {x y a b c d : ℚ} (p : raw x y a b c d 1) (e : equation x y=0) : False := by
  have f : norm (a^2) (b^2) (c^2) (d^2)=0 := by
    rw [p.1,p.2.1,p.2.2.1,p.2.2.2,specialization,e,mul_zero]
  rw [four] at f
  have h (s u : ℚ) (hs : s^2=b^2) (hu : u^2=d^2) :
      pair (a^2+b^2) (c^2+d^2) (2*a*s) (2*c*u) ≠ 0 := by
    simpa only [hs,hu] using no_pair a s c u
  exact mul_ne_zero (mul_ne_zero (h b d rfl rfl) (h b (-d) rfl (neg_sq d)))
    (mul_ne_zero (h (-b) d (neg_sq b) rfl) (h (-b) (-d) (neg_sq b) (neg_sq d))) f

end D19.Sextic
