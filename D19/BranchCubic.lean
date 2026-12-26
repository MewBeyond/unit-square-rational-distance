import D19.Extremal

/-! A degree-three projection from a rational normalization cannot have
the four finite square labels as branch values over Q(i). -/
namespace D19.BranchCubic

def realPart (a b t : ℤ) :=
  a^4-6*a^3*t-6*a^2*b^2-36*a^2*t^2+18*a*b^2*t-54*a*t^3+b^4+36*b^2*t^2-27*t^4

def imagPart (a b t : ℤ) :=
  4*a^3*b-18*a^2*b*t-4*a*b^3-72*a*b*t^2+6*b^3*t-54*b*t^3

theorem modThree (a : ℤ) : (a%3=0 ∧ a^4%3=0) ∨ a^4%3=1 := by
  let t := a/3
  have he : a=3*t+a%3 := by unfold t; omega
  have hr : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
  rcases hr with h|h|h
  · have e : a^4=3*(27*t^4) := by rw [he,h]; ring
    omega
  · have e : a^4=3*(27*t^4+36*t^3+18*t^2+4*t)+1 := by rw [he,h]; ring
    omega
  · have e : a^4=3*(27*t^4+72*t^3+72*t^2+32*t+5)+1 := by rw [he,h]; ring
    omega

theorem divisible {a b t : ℤ} (h : realPart a b t=0) :
    3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ t := by
  have e : a^4+b^4=3*(2*a^3*t+2*a^2*b^2+12*a^2*t^2-6*a*b^2*t+18*a*t^3-12*b^2*t^2+9*t^4) := by
    unfold realPart at h; linear_combination h
  have ha := modThree a
  have hb := modThree b
  have da : 3 ∣ a := by omega
  have db : 3 ∣ b := by omega
  refine ⟨da,db,?_⟩
  obtain ⟨u,rfl⟩ := da
  obtain ⟨v,rfl⟩ := db
  have eq : t^4=3*(u^4-2*u^3*t-6*u^2*v^2-4*u^2*t^2+6*u*v^2*t-2*u*t^3+v^4+4*v^2*t^2) := by
    unfold realPart at h
    apply mul_left_cancel₀ (by decide : (27:ℤ)≠0)
    linear_combination -h
  have := modThree t
  omega

theorem descent (n : ℕ) {a b t : ℤ} (pos : 0<t) (ht : t.natAbs=n)
    (h : realPart a b t=0) : False := by
  induction n using Nat.strong_induction_on generalizing a b t with
  | h n ih =>
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩ := divisible h
    apply ih w.natAbs (by omega) (a:=u) (b:=v) (t:=w) (by omega) rfl
    apply mul_left_cancel₀ (by decide : (81:ℤ)≠0)
    unfold realPart at *
    linear_combination h

variable {K : Type*} [Field K] [CharZero K]

def poly (c : K) := c^4-6*c^3-36*c^2-54*c-27

theorem split {i : K} (hi : i^2= -1) (x y : ℚ)
    (e : (x:K)+i*y=0) : x=0 ∧ y=0 := by
  have sq : (x:K)^2+(y:K)^2=0 := by
    linear_combination (x-i*(y:K))*e+(y:K)^2*hi
  have h : x^2+y^2=0 := by exact_mod_cast sq
  constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

theorem obstruction {i : K} (hi : i^2= -1) (x y : ℚ)
    (h : poly ((x:K)+i*y)=0) : False := by
  obtain ⟨n,a,b,hn,ha,hb,_⟩ := Rational.primitive_pair x y
  let t : ℤ := n
  have pos : 0<t := by unfold t; omega
  have hx : (t:K)*(x:K)=(a:K) := by unfold t; exact_mod_cast ha
  have hy : (t:K)*(y:K)=(b:K) := by unfold t; exact_mod_cast hb
  let w : K := (a:K)+i*b
  have ew : w=(t:K)*(x+i*(y:K)) := by unfold w; rw [← hx,← hy]; ring
  have cleared : w^4-6*t*w^3-36*(t:K)^2*w^2-54*(t:K)^3*w-27*(t:K)^4=0 := by
    rw [ew]
    unfold poly at h
    linear_combination (t:K)^4*h
  have e : (((realPart a b t:ℤ):ℚ):K)+i*(((imagPart a b t:ℤ):ℚ):K)=0 := by
    unfold realPart imagPart
    push_cast
    unfold w at cleared
    linear_combination cleared+(b:K)^2*(-6*(a:K)^2-4*a*b*i+18*a*t-(b:K)^2*i^2+
      (b:K)^2+6*b*i*t+36*(t:K)^2)*hi
  have hp := (split hi _ _ e).1
  exact descent t.natAbs pos rfl (a:=a) (b:=b) (by exact_mod_cast hp)

def disc (a b c d : K) := b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d

theorem harmonic {a b c : K} (value : a+b=c+1) (critical : 3*a+2*b=c)
    (ram : disc a b c 1=0) : poly c=0 := by
  have ha : a= -c-2 := by linear_combination critical-2*value
  have hb : b=2*c+3 := by linear_combination 3*value-critical
  rw [ha,hb] at ram
  unfold disc at ram
  unfold poly
  apply mul_left_cancel₀ (by norm_num : (8:K)≠0)
  linear_combination ram

theorem no_projection {i a b : K} (hi : i^2= -1) (x y : ℚ)
    (value : a+b=x+i*(y:K)+1) (critical : 3*a+2*b=x+i*(y:K))
    (ram : disc a b (x+i*(y:K)) 1=0) : False :=
  obstruction hi x y (harmonic value critical ram)

end D19.BranchCubic
