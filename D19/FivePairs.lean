import D19.FiveDirections

/-! Algebraic tests on the two paired quintic configurations. -/
namespace D19.Five

section Quartics
variable {K : Type*} [Field K]

theorem cross {s t : K} (hs : s≠0) (ht : t≠0) :
    s+t=s*t*(1/s+1/t) := by field_simp; ring

theorem grid {i : K} (hi : i^2= -1) (x y : K) :
    (x+i*y)^4-(x-i*y)^4=8*i*x*y*(x^2-y^2) ∧
    (x+i*y)^4+(x-i*y)^4=2*(x^4-6*x^2*y^2+y^4) := by
  constructor
  · linear_combination 8*i*x*y^3*hi
  · linear_combination (12*x^2*y^2+2*(i^2-1)*y^4)*hi

theorem lines {i x y : K} [CharZero K] (hi : i^2= -1)
    (s : (x+i*y)^4= -4) (t : (x-i*y)^4= -4) (nz : x≠0) :
    y=0 ∨ x=y ∨ x= -y := by
  have ni : i≠0 := by intro e; rw [e] at hi; norm_num at hi
  have e : 8*i*x*(y*(x^2-y^2))=0 := by linear_combination s-t-(grid hi x y).1
  have N : 8*i*x≠0 := mul_ne_zero (mul_ne_zero (by norm_num) ni) nz
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left N) with h|h
  · exact Or.inl h
  · exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h))

theorem interpolate {i x y U V : K} [CharZero K] (hi : i^2= -1)
    (s : (x+i*y)^4= -4) (uv : U*V=y*(x^2-y^2)) (L : K) :
    2*x*(U+i*V*L)^2=2*x*(U^2-V^2*L^2)-(x^4-6*x^2*y^2+y^4+4)*L := by
  obtain ⟨a,b⟩ := grid hi x y
  linear_combination 2*x*V^2*L^2*hi+4*i*x*L*uv+L*s-L*a/2-L*b/2

end Quartics

theorem tangent {a c d : ℚ} (cd : c*d=2) :
    c^2-d^2*a^2+4*a≠0 := by
  intro eq
  have h : (d^2*a-2)^2=8 := by
    linear_combination -d^2*eq+(c*d+2)*cd
  exact Rational.no_sqrt_two ((d^2*a-2)/2) (by linarith)

def weight (first : Bool) (a b : ℚ) :=
  if first then a*b else 5*a^2+4*a*b+b^2

theorem axes {first : Bool} {a b : ℚ} (p : a+b≠0)
    (h : weight first a b=0) : first=true ∧ (a=0 ∨ b=0) := by
  cases first
  · simp [weight] at h
    have az : a=0 := by nlinarith [sq_nonneg (2*a+b)]
    rw [az] at h
    exact (p (by nlinarith)).elim
  · exact ⟨rfl,mul_eq_zero.mp h⟩

/-- H has fourteen roots with multiplicity. At most four are odd.
The residual discriminant has order at least one per pair except
possibly for the loss of one pair from the linear factor. -/
theorem paired {first : Bool} {a b : ℚ} {odd pairs m n : ℕ}
    (p : a+b≠0) (count : 2*pairs+odd=14) (ram : odd≤4)
    (order : pairs≤m+3*n+1)
    (clean : weight first a b≠0 → pairs≤m+3*n)
    (smoothM : m≤1) (smoothN : n≤1)
    (cop : first=true → a=0 ∨ b=0 → m=0 ∨ n=0) : False := by
  by_cases h : weight first a b=0
  · obtain ⟨s,k⟩ := axes p h
    have := cop s k
    omega
  · have := clean h
    omega

theorem degree {e : ℕ} (pos : 0<e) (hi : e≤4) (div : 4 ∣ 5*e) : e=4 := by omega

theorem common_poles (S : Type*) [Fintype S] (size : Fintype.card S ≤ 10)
    (T : Fin 5 × Fin 5 → S) (inj : Function.Injective T) : False := by
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_fin] at h
  omega

end D19.Five
