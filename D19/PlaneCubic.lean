import D19.CubicEvents

/-! Final tangency obstruction, and the genus and count bounds for cubics. -/
namespace D19.PlaneCubic

def form {K : Type*} [Field K] (a b c d e x y : K) :=
  a*x^2+b*x*y+c*y^2+e*x^3+d*x^2*y-(a+e+b+d)*x*y^2-c*y^3

/-- Real and imaginary parts of the three coefficients of
F(u+s,1+i*s)/s after removing the constant term F(u,1). -/
def coeff {K : Type*} [Field K] (a b c d e u : K) :=
  let r := a+e+b+d
  ((e+r,d+c),(a+2*c+3*e*u+d+r*u,b+2*d*u-2*r),
    (2*a*u+b+3*e*u^2+2*d*u-r,b*u-c+d*u^2-2*r*u))

variable {K : Type*} [Field K]

theorem expansion (a b c d e u s i : K) (hi : i^2= -1) :
    let (A,B,C) := coeff a b c d e u
    form a b c d e (u+s) (1+i*s) = form a b c d e u 1 +
      s*((A.1+i*A.2)*s^2+(B.1+i*B.2)*s+C.1+i*C.2) := by
  dsimp [coeff,form]
  linear_combination -(a+e+b+d)*(u+s)*s^2*hi - c*(3+i*s)*s^2*hi + c*s^2*hi

def pairDisc (a b c d e u : K) :=
  let (A,B,C) := coeff a b c d e u
  (B.1^2-B.2^2-4*(A.1*C.1-A.2*C.2),2*B.1*B.2-4*(A.1*C.2+A.2*C.1))

theorem components (a b c d e u i : K) (hi : i^2= -1) :
    let (A,B,C) := coeff a b c d e u
    let h := pairDisc a b c d e u
    (B.1+i*B.2)^2-4*(A.1+i*A.2)*(C.1+i*C.2) = h.1+i*h.2 := by
  dsimp [pairDisc]
  generalize coeff a b c d e u = k
  obtain ⟨A,B,C⟩ := k
  dsimp
  linear_combination (B.2^2-4*A.2*C.2)*hi

theorem obstruction (a b c d e : ℚ) (first : pairDisc a b c d e 0=(0,0))
    (second : pairDisc a b c d e 1=(0,0)) :
    ∀ x y, form a b c d e x y=(1-y)*(a*x^2+b*x*y+c*y^2) := by
  have h₀ := congrArg Prod.fst first
  have h₁ := congrArg Prod.fst second
  have h₂ := congrArg Prod.snd second
  dsimp [pairDisc,coeff] at h₀ h₁ h₂
  have t : (a+d)^2=2*e^2 := by linear_combination -h₀-h₁/2-h₂/2
  have he := Rational.twice_square t
  rw [he] at t
  have hd : a+d=0 := by nlinarith
  intro x y
  unfold form
  rw [he,show d= -a by linarith]
  ring

theorem cubic_bound {g h n b : ℤ} (rh : RH g h n b) (genus : 0≤h ∧ h≤1)
    (rank : 0<n ∧ n≤16) (branch : 0≤b ∧ b≤24) : g≤97 := by
  unfold RH at rh
  have ht := mul_le_mul_of_nonneg_left
    (show 4*(h-1)+b ≤ 24 by omega) rank.1.le
  linarith [rank.2]

open CubicEvents

/-- Geometric inputs for a rational plane cubic with at least one smooth
rational-distance point and a putative low-genus lift. The three branches
record the ramification normal form, the line intersection obstruction,
and the two residual tangencies in normalized coordinates. -/
structure Incidence (K : Type*) [Field K] where
  i : K
  root : i^2= -1
  p : Pattern
  member : p ∈ patterns
  possible : feasible p = true
  atVertex : vertices p = true
  atGrid : complexPoints p = true
  noLine : collinear p = false
  fourBranches : ramification p = false → ∃ (a b : K) (x y : ℚ),
    a+b=x+i*(y:K)+1 ∧ 3*a+2*b=x+i*(y:K) ∧ BranchCubic.disc a b (x+i*(y:K)) 1=0
  normalized : finalShape p = true → ∃ a b c d e : ℚ,
    pairDisc a b c d e 0=(0,0) ∧ pairDisc a b c d e 1=(0,0) ∧
    ¬ ∀ x y, form a b c d e x y=(1-y)*(a*x^2+b*x*y+c*y^2)

theorem no_incidence [CharZero K] (e : Incidence K) : False := by
  have ram : ramification e.p=true := by
    cases h : ramification e.p with
    | true => rfl
    | false =>
      obtain ⟨a,b,x,y,h₁,h₂,h₃⟩ := e.fourBranches h
      exact (BranchCubic.no_projection e.root x y h₁ h₂ h₃).elim
  have inLast : e.p ∈ last := by
    simp only [last,four,three,two,one,List.mem_filter,e.member,e.possible,
      ram,e.atVertex,e.atGrid,e.noLine,Bool.not_false,and_self]
  have shape := List.all_eq_true.mp complete.2.2.2.2.2.2.2.2.2 e.p inLast
  obtain ⟨a,b,c,d,t,f,g,ne⟩ := e.normalized shape
  exact ne (obstruction a b c d t f g)

/-- On a real elliptic normalization only the smallest real root can
represent a nonconstant two-torsion class of constant sign. -/
theorem sign_change {a b c : ℝ} (ab : a<b) (bc : b<c) {e : ℝ}
    (he : e=b ∨ e=c) :
    let x := (a+b)/2
    let y := c+1
    0<(x-a)*(x-b)*(x-c) ∧ 0<(y-a)*(y-b)*(y-c) ∧ x-e<0 ∧ 0<y-e := by
  let x := (a+b)/2
  let y := c+1
  have sub₁ : 0<x-a := by unfold x; linarith
  have sub₂ : x-b<0 := by unfold x; linarith
  have sub₃ : x-c<0 := by unfold x; linarith
  have u₁ : 0<y-a := by unfold y; linarith
  have u₂ : 0<y-b := by unfold y; linarith
  have u₃ : 0<y-c := by unfold y; linarith
  refine ⟨mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg sub₁ sub₂) sub₃,
    mul_pos (mul_pos u₁ u₂) u₃,?_⟩
  rcases he with rfl|rfl
  · exact ⟨sub₂,u₂⟩
  · exact ⟨sub₃,u₃⟩

end D19.PlaneCubic
