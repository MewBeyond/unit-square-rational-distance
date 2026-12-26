import D19.GaussianQuartic

/-! The terminal steps for the quintic with a circular point. -/
namespace D19.QuinticGrid

variable {K : Type*} [Field K] [CharZero K]

theorem imaginary_nonsquare {i : K} (hi : i^2= -1)
    (x y : ℚ) (eq : ((x:K)+i*y)^2=i ∨ ((x:K)+i*y)^2= -i) : False := by
  have h : x^2-y^2=0 ∧ (2*x*y=1 ∨ 2*x*y= -1) := by
    rcases eq with u|u
    · have e : (↑(x^2-y^2:ℚ):K)+i*(↑(2*x*y-1:ℚ):K)=0 := by
        push_cast
        linear_combination u-(y:K)^2*hi
      obtain ⟨v,w⟩ := BranchCubic.split hi _ _ e
      exact ⟨v,Or.inl (by linarith)⟩
    · have e : (↑(x^2-y^2:ℚ):K)+i*(↑(2*x*y+1:ℚ):K)=0 := by
        push_cast
        linear_combination u-(y:K)^2*hi
      obtain ⟨v,w⟩ := BranchCubic.split hi _ _ e
      exact ⟨v,Or.inr (by linarith)⟩
  apply Rational.no_sqrt_two (2*x)
  have k := sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h.1)
  rcases k with k|k <;> rcases h.2 with e|e <;>
    rw [k] at * <;> nlinarith [sq_nonneg y]

theorem leading {i A B U W : K} (hi : i^2= -1) (nz : A≠0)
    (left : B+A=U^2*(B-A)) (right : B+i*A=W^2*(B-i*A))
    (hu : U≠0)
    (gauss : ∃ a b c d : ℚ, U=(a:K)+i*b ∧
      W*((1-i)*U^2+(1+i))=(c:K)+i*d) : B=0 := by
  obtain ⟨a,b,c,d,j,k⟩ := gauss
  exact GaussianQuartic.two_ratios hi nz left right
    (GaussianQuartic.obstruction hi a b c d j k hu)

theorem simple_factors (x y : ℚ) :
    0<8*x^2-4*x+1 ∧ 0<4*(x+y-2)^2+1 ∧ (2*x+2*y-3)^2-2≠0 := by
  exact ⟨by nlinarith [sq_nonneg (4*x-1)],by positivity,
    sub_ne_zero.mpr (Rational.no_sqrt_two _)⟩

def exception (x y : ℚ) : Prop :=
  (x= -1/4 ∧ y= -1/4) ∨ (x=1/4 ∧ y=5/4)

def singular (x y : ℚ) : Prop :=
  (x=0 ∧ y=1/2) ∨ (x=1/2 ∧ y=1) ∨ (x=1/4 ∧ y=5/4)

/-- The zero and singular loci used here come from the independent
elimination. Both remaining parameters have ten odd branch values. -/
theorem exceptional {x y : ℚ} (p : 2*x-2*y+1≠0)
    (h : 4*(x-y)^2+(4*x+1)^2=0 ∨ 4*(y-x-1)^2+(4*x-1)^2=0 ∨ singular x y) :
    exception x y := by
  rcases h with u|v|h
  · have a : x-y=0 := by nlinarith [sq_nonneg (4*x+1)]
    have b : 4*x+1=0 := by nlinarith [sq_nonneg (x-y)]
    exact Or.inl ⟨by linarith,by linarith⟩
  · have a : y-x-1=0 := by nlinarith [sq_nonneg (4*x-1)]
    have b : 4*x-1=0 := by nlinarith [sq_nonneg (y-x-1)]
    exact Or.inr ⟨by linarith,by linarith⟩
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|t
    · norm_num at p
    · norm_num at p
    · exact Or.inr t

theorem decic {x y : ℚ} {m n b : ℕ}
    (p : 2*x-2*y+1≠0)
    (order : 4*(x-y)^2+(4*x+1)^2≠0 → 4*(y-x-1)^2+(4*x-1)^2≠0 → 5≤m+3*n)
    (sieve : 1<m → singular x y) (smooth : n≤1)
    (test : exception x y → b=10) (ram : b≤4) : False := by
  have h : 4*(x-y)^2+(4*x+1)^2=0 ∨ 4*(y-x-1)^2+(4*x-1)^2=0 ∨ singular x y := by
    by_cases e : 4*(x-y)^2+(4*x+1)^2=0
    · exact Or.inl e
    by_cases h : 4*(y-x-1)^2+(4*x-1)^2=0
    · exact Or.inr (Or.inl h)
    have := order e h
    exact Or.inr (Or.inr (sieve (by omega)))
  have := test (exceptional p h)
  omega

end D19.QuinticGrid
