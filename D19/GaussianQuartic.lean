import D19.ThirdProjection
import D19.Descent

/-! The elliptic obstruction for a linear leading coefficient. Both
rational maps and the two conjugate secants are given by coordinates. -/
namespace D19.GaussianQuartic

private theorem second {z j : ℚ} (hz : 4<z)
    (hj : j^2=z^3-16*z) : False := by
  let u := z+4
  have e : j^2=u*(u^2-12*u+32) := by unfold u; linear_combination hj
  have pos : 0<u := by unfold u; linarith
  have jp : 0<j^2 := by
    rw [hj,show z^3-16*z=z*(z+4)*(z-4) by ring]
    have h : 0<z := by linarith
    have h' : 0<z-4 := by linarith
    positivity
  let w := (u^2-12*u+32)/u
  have wp : 0<w := div_pos (pos_of_mul_pos_right (e ▸ jp) pos.le) pos
  have eq : (j*(1-32/u^2))^2=w*(w^2+24*w+16) := by
    unfold w
    rw [mul_pow,e]
    field_simp
    ring
  apply Rational.no_positive_cubic (Or.inr rfl)
    (x:=w/4) (y:=j*(1-32/u^2)/8) _ (by positivity)
  unfold Rational.cubic
  push_cast
  linear_combination eq/64

theorem rational {x y : ℚ} (he : y^2=x^3+4*x) : x=0 ∨ x=2 := by
  by_cases hz : x=0
  · exact Or.inl hz
  right
  have pos : 0<x := by
    have ha : 0<x*(x^2+4) := by
      have h : x*(x^2+4)≠0 := mul_ne_zero hz (by positivity)
      exact lt_of_le_of_ne (by nlinarith [sq_nonneg y]) (Ne.symm h)
    exact pos_of_mul_pos_left ha (by positivity)
  by_contra hn
  have high : 4<(x^2+4)/x := by
    rw [lt_div_iff₀ pos]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  apply second (j:=y*(1-4/x^2)) high
  rw [mul_pow,he]
  field_simp
  ring

/-- For X=c+di, Y=a+bi the line through P and its conjugate
has real slope b/d and rational intercept. Its third abscissa
times the norm of X is the square of the intercept. -/
private theorem secant {c d a b n : ℚ} (hd : d≠0) (hn : n≠0)
    (norm : c^2+d^2=n^2)
    (re : a^2-b^2=c^3-3*c*d^2+4*c) (im : 2*a*b=d*(3*c^2-d^2+4)) :
    (b/d)^2=2*c := by
  let m := b/d
  let t := a-m*c
  let r := m^2-2*c
  have hm : m*d=b := div_mul_cancel₀ _ hd
  rw [← hm] at re im
  have k : 2*a*m=3*c^2-d^2+4 := by
    apply mul_left_cancel₀ hd
    linear_combination im
  have pr : t^2=n^2*r := by
    unfold t r
    linear_combination re-c*k+(m^2-2*c)*norm
  have hr : (m*r+t)^2=r^3+4*r := by
    unfold t r
    linear_combination re+(m^2-3*c)*k
  rcases rational hr with u|u
  · exact sub_eq_zero.mp u
  · rw [u,mul_comm] at pr
    exact (hn (Rational.twice_square pr)).elim

theorem coordinates {c d a b n : ℚ} (hn : n≠0)
    (norm : c^2+d^2=n^2)
    (re : a^2-b^2=c^3-3*c*d^2+4*c) (im : 2*a*b=d*(3*c^2-d^2+4)) :
    (d=0 ∧ (c=2 ∨ c= -2)) ∨ (c=0 ∧ d^2=4) := by
  by_cases dz : d=0
  · left
    rw [dz] at norm re im
    have nz : c≠0 := by
      intro h
      rw [h] at norm
      nlinarith [sq_pos_of_ne_zero hn]
    refine ⟨dz,?_⟩
    rcases mul_eq_zero.mp (show a*b=0 by linarith) with h|h
    · rw [h] at re
      have hx := rational (x:=-c) (y:=b) (by linarith)
      exact Or.inr (by rcases hx with w|w <;> first | exact (nz (by linarith)).elim | linarith)
    · rw [h] at re
      exact Or.inl ((rational (x:=c) (y:=a) (by linarith)).resolve_left nz)
  right
  have s := secant dz hn norm re im
  have t := secant (c:=-c) (d:=-d) (a:=-b) (b:=a)
    (neg_ne_zero.mpr dz) hn (by linarith) (by linarith) (by linarith)
  have cz : c=0 := by nlinarith [sq_nonneg (b/d),sq_nonneg (a/(-d))]
  have bz : b=0 := (div_eq_zero_iff.mp (by nlinarith [sq_nonneg (b/d)] : b/d=0)).resolve_right dz
  rw [cz,bz] at im
  have k : d*(4-d^2)=0 := by linarith
  exact ⟨cz,by linarith [(mul_eq_zero.mp k).resolve_left dz]⟩


variable {K : Type*} [Field K] [CharZero K]

private theorem descend {i : K} (hi : i^2= -1) (c d a b : ℚ)
    (eq : ((a:K)+i*b)^2=((c:K)+i*d)^3+4*((c:K)+i*d)) :
    a^2-b^2=c^3-3*c*d^2+4*c ∧ 2*a*b=d*(3*c^2-d^2+4) := by
  have e : (↑(a^2-b^2-(c^3-3*c*d^2+4*c):ℚ):K)+i*(↑(2*a*b-d*(3*c^2-d^2+4):ℚ):K)=0 := by
    push_cast
    linear_combination eq+(3*(c:K)*d^2+i*(d:K)^3-(b:K)^2)*hi
  obtain ⟨u,v⟩ := BranchCubic.split hi _ _ e
  exact ⟨sub_eq_zero.mp u,sub_eq_zero.mp v⟩

theorem obstruction {i : K} (hi : i^2= -1) (x y a b : ℚ) {U V : K}
    (hu : U=(x:K)+i*y) (hv : V=(a:K)+i*b) (nz : U≠0)
    (eq : V^2=2*(U^4+1)) : U^2=1 ∨ U^2= -1 := by
  let c := 2*(x^2-y^2)
  let d := 4*x*y
  let n := 2*(x^2+y^2)
  have pos : 0<n := by
    unfold n
    by_contra! h
    have hx : x=0 := by nlinarith [sq_nonneg y]
    have hy : y=0 := by nlinarith [sq_nonneg x]
    simp [hx,hy] at hu
    exact nz hu
  have norm : c^2+d^2=n^2 := by unfold c d n; ring
  have ex : 2*U^2=(c:K)+i*d := by
    unfold c d
    rw [hu]
    push_cast
    linear_combination 2*(y:K)^2*hi
  have ey : 2*U*V=(↑(2*(x*a-y*b):ℚ):K)+i*(↑(2*(x*b+y*a):ℚ):K) := by
    rw [hu,hv]
    push_cast
    linear_combination 2*(y:K)*b*hi
  have curve : (2*U*V)^2=(2*U^2)^3+4*(2*U^2) := by linear_combination 4*U^2*eq
  rw [ex,ey] at curve
  obtain ⟨re,im⟩ := descend hi _ _ _ _ curve
  rcases coordinates pos.ne' norm re im with ⟨u,w|w⟩|⟨u,w⟩
  · left
    rw [u,w] at ex
    push_cast at ex
    linear_combination ex/2
  · right
    rw [u,w] at ex
    push_cast at ex
    linear_combination ex/2
  · have e : n=2 := by nlinarith
    unfold c at u
    unfold n at e
    exact (Rational.no_sqrt_two (2*x) (by linarith)).elim

theorem two_ratios {i A B U W : K} (hi : i^2= -1) (nz : A≠0)
    (left : B+A=U^2*(B-A)) (right : B+i*A=W^2*(B-i*A))
    (test : (W*((1-i)*U^2+(1+i)))^2=2*(U^4+1) → U^2=1 ∨ U^2= -1) : B=0 := by
  have e : B-A≠0 := by
    intro h
    rw [h] at left
    exact nz (by linear_combination (left-h)/2)
  have m : ((1-i)*U^2+(1+i))*(B-A)=2*(B-i*A) := by
    linear_combination -(1-i)*left
  have n : ((1+i)*U^2+(1-i))*(B-A)=2*(B+i*A) := by
    linear_combination -(1+i)*left
  have k : W^2*((1-i)*U^2+(1+i))=(1+i)*U^2+(1-i) := by
    apply mul_right_cancel₀ e
    linear_combination W^2*m-n-2*right
  have h : (W*((1-i)*U^2+(1+i)))^2=2*(U^4+1) := by
    linear_combination ((1-i)*U^2+(1+i))*k-(U^2-1)^2*hi
  rcases test h with u|u
  · rw [u] at left
    exact (nz (by linear_combination left/2)).elim
  · rw [u] at left
    linear_combination left/2

end D19.GaussianQuartic
