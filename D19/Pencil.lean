import D19.DegreeSix

/-! Equations of the residual sextic pencil, collisions, and the
degree-five graphs giving the sextics of unequal projection degrees. -/
namespace D19.Pencil
variable {K : Type*} [Field K]

def W (l t : K) := l^2+2*l*t-1
def P (l t : K) := (l+t-1)*(l+t+1)*(W l t+2)
def Q (l t : K) := l*(2*t+l)*(l^2+2*l*t+2*t^2-1)

theorem restriction (a b c d L : K) :
    let A := a+d
    let B := a-d
    let C := b+c
    let D := b-c
    let G := a^2-b^2-c^2+d^2
    (2*(a^2-b^2)+L)^2+(2*(a^2-c^2)+L)^2-8*a^2*L =
      2*((A^2-L)*(B^2-L)+C^2*D^2)+2*G*(2*A*B+2*L+G) := by
  dsimp; ring

theorem pencil (t C l : K) :
    (t^2-(t+l)^2)*(C^2+1-t^2-(t+l)^2)+C^2=Q l t-W l t*C^2 := by
  unfold Q W; ring

theorem other (t l : K) : P l t=Q l t+(1-t^2)*W l t := by
  unfold P Q W; ring

theorem pole {t l : K} (h : W l t=0) : Q l t=2*t^2 := by
  unfold Q; unfold W at h
  linear_combination (l^2+2*l*t+2*t^2)*h

theorem collisions (l : K) :
    Q l 1=l*(l+2)*(l+1)^2 ∧ Q l (-1)=l*(l-2)*(l-1)^2 ∧
    W l (1-l)+2= -(l^2-2*l-1) ∧ W l (-1-l)+2= -(l^2+2*l-1) ∧
    W l 1=(l^2+2*l-1) ∧ W l (-1)=(l^2-2*l-1) := by
  unfold Q W
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem triple (l t : K) :
    2*Q l t=l*(2*t+l)^3+l*(2*t+l)*(l^2-2) := by unfold Q; ring

theorem ramification {g b : ℤ} (h : 4*(g-1)=4*(-4+b))
    (v : b=5 ∨ b=6 ∨ b=7) : g=b-3 ∧ 2≤g ∧ g≤4 := by omega

theorem five (u : K) {i : K} (hi : i^2= -1) :
    u*(u^4+(-1+2*i))-((-1+2*i)*u^4+1) =
      (u-1)*(u^2+(1-i)*u+1)^2 := by
  linear_combination -((u-1)*u^2)*hi

theorem unit_circle {q : ℝ} (hq : 0≤q)
    (h : q^4*(q^2+2*q+5)=1+2*q+5*q^2) : q=1 := by
  have z : (q-1)*(q+1)*(q^4+2*q^3+6*q^2+2*q+1)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp z).resolve_right (by positivity))).resolve_right (by positivity))

theorem norm_five {a b : ℤ} (h : a^2+b^2=5) (ha : a%2=1) (hb : b%2=0)
    (pos : 0<a) : a=1 ∧ (b= -2 ∨ b=2) := by
  have x : a≤2 := by nlinarith [sq_nonneg b]
  have y : -2≤b := by nlinarith [sq_nonneg a]
  have z : b≤2 := by nlinarith [sq_nonneg a]
  have k : a=1 := by omega
  rw [k] at h
  have nb : b≠0 := by intro eq; norm_num [eq] at h
  omega

/-- A rational affine lift cannot give a signed denominator zero, or
either of the two degeneracies in the residual parameter. -/
theorem no_diagonal {x y a b c d : ℚ} (p : raw x y a b c d 1) :
    b-c≠0 ∧ a+d≠0 := by
  constructor
  · intro h
    have e : x=y := by
      have s : b^2=c^2 := by rw [sub_eq_zero.mp h]
      linarith [p.2.1,p.2.2.1]
    rw [e] at p
    exact Rational.diagonal p.1 p.2.2.2
  · intro h
    have e : y=1-x := by
      have s : a^2=d^2 := by rw [show a= -d by linarith]; ring
      linarith [p.1,p.2.2.2]
    rw [e] at p
    apply Rational.diagonal (x:=x) (a:=c) (d:=b) <;> linarith [p.2.1,p.2.2.1]

theorem no_mid {x y a b c d : ℚ} (p : raw x y a b c d 1)
    (h : (a+d)^2=(b-c)^2) : False := by
  have q := (distance_differences p).2.2
  have e : (a-d)^2=(b+c)^2 := by linarith
  have no₁ : a^2≠b^2 := by
    intro h₁
    have u : x=1/2 := by linarith [p.1,p.2.1]
    rw [u] at p
    apply Rational.no_midline (t:=y) (a:=a) (b:=c) (c:=b) (d:=d)
    exact ⟨by linarith [p.1],by linarith [p.2.2.1],by linarith [p.2.1],
      by linarith [p.2.2.2]⟩
  have no₂ : a^2≠c^2 := by
    intro h₂
    have u : y=1/2 := by linarith [p.1,p.2.2.1]
    rw [u] at p
    exact Rational.no_midline p
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with f|f <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with z|z
  · exact no₁ (by rw [show a=b by linarith])
  · exact no₂ (by rw [show a= -c by linarith]; ring)
  · exact no₂ (by rw [show a=c by linarith])
  · exact no₁ (by rw [show a= -b by linarith]; ring)

variable [CharZero K]

theorem irrational_coeff {s : K} (hs : s^2=2) {v w : ℚ}
    (h : (v:K)=s*w) : w=0 := by
  by_contra hw
  have a : s=((v/w:ℚ):K) := by
    have wn : (w:K)≠0 := by exact_mod_cast hw
    rw [Rat.cast_div,h,mul_div_cancel_right₀ _ wn]
  rw [a] at hs
  exact Rational.no_sqrt_two _ (by exact_mod_cast hs)

theorem rational_component {s : K} (hs : s^2=2) {v w : ℚ}
    (h : s=v+s*w) : v=0 := by
  have r : 1-w=0 := irrational_coeff hs (v:=v) (by push_cast; linear_combination -h)
  have w1 : w=1 := by linarith
  rw [w1] at h
  push_cast at h
  have nv : (v:K)=0 := by linear_combination -h
  exact_mod_cast nv

theorem no_special {x y a b c d : ℚ} (p : raw x y a b c d 1)
    {s l : K} (hs : s^2=2)
    (u : s=(↑(a+d:ℚ):K)+l*↑(b-c:ℚ))
    (bad : l^2=4 ∨ l^2=2 ∨ (l-1)^2=2 ∨ (l+1)^2=2) : False := by
  let A := a+d
  let D := b-c
  change s=(A:K)+l*D at u
  rcases bad with h|h|h|h
  · have e : l^2=(2:K)^2 := by linear_combination h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with k|k
    · have e' : s=↑(A+2*D:ℚ) := by push_cast; rw [u,k]
      rw [e'] at hs; exact Rational.no_sqrt_two _ (by exact_mod_cast hs)
    · have e' : s=↑(A+(-2)*D:ℚ) := by push_cast; rw [u,k]
      rw [e'] at hs; exact Rational.no_sqrt_two _ (by exact_mod_cast hs)
  · rw [←hs] at h
    apply (no_diagonal p).2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with k|k
    · exact rational_component hs (v:=A) (w:=D) (by linear_combination u + (D:K)*k)
    · exact rational_component hs (v:=A) (w:= -D) (by push_cast; linear_combination u + (D:K)*k)
  all_goals
    rw [←hs] at h
    apply no_mid p
    change A^2=D^2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with k|k
  · have v := rational_component hs (v:=A+D) (w:=D)
      (by push_cast; linear_combination u + (D:K)*k)
    rw [show A= -D by linarith]; ring
  · have v := rational_component hs (v:=A+D) (w:= -D)
      (by push_cast; linear_combination u + (D:K)*k)
    rw [show A= -D by linarith]; ring
  · have v := rational_component hs (v:=A-D) (w:=D)
      (by push_cast; linear_combination u + (D:K)*k)
    rw [show A=D by linarith]
  · have v := rational_component hs (v:=A-D) (w:= -D)
      (by push_cast; linear_combination u + (D:K)*k)
    rw [show A=D by linarith]

end D19.Pencil
