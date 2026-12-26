import D19.Coverage

/-! Arithmetic of the extra conics. -/
namespace D19.Rational

theorem square_mod_four (x : ℤ) :
    (x%2=0 ∧ x^2%4=0) ∨ (x%2=1 ∧ x^2%4=1) := by
  let k := x/2
  by_cases h : x%2=0
  · have hx : x=2*k := by unfold k; omega
    have e : x^2=4*k^2 := by rw [hx]; ring
    omega
  · have hx : x=2*k+1 := by unfold k; omega
    have e : x^2=4*(k^2+k)+1 := by rw [hx]; ring
    omega

theorem not_both_odd {a b z : ℤ} (h : z^2=a^2+b^2) :
    a%2=0 ∨ b%2=0 := by
  have := square_mod_four a
  have := square_mod_four b
  have := square_mod_four z
  omega

theorem denominator_even {a b t z w v u : ℤ} (h₀ : z^2=a^2+b^2)
    (h₁ : w^2=(a-t)^2+b^2) (h₂ : v^2=a^2+(b-t)^2) (h₃ : u^2=(a-t)^2+(b-t)^2) :
    t%2=0 := by
  have := not_both_odd h₀
  have := not_both_odd h₁
  have := not_both_odd h₂
  have := not_both_odd h₃
  omega

theorem extra_diagonal {a b t z w v u : ℤ}
    (primitive : ¬(a%2=0 ∧ b%2=0 ∧ t%2=0)) (h₀ : z^2=a^2+b^2)
    (h₁ : w^2=(a-t)^2+b^2) (h₂ : v^2=a^2+(b-t)^2) (h₃ : u^2=(a-t)^2+(b-t)^2)
    (ellipse : (a+b-t)^2+2*(a-b)^2=2*t^2) : False := by
  have := denominator_even h₀ h₁ h₂ h₃
  have := not_both_odd h₀
  have := square_mod_four (a+b-t)
  omega

theorem extra_edge {x y : ℚ}
    (coefficient : x^2-x+y^2-1=0) (constant : y^2-1=0) :
    x=0 ∨ x=1 := by
  have : x*(x-1)=0 := by linear_combination coefficient-constant
  exact (mul_eq_zero.mp this).imp_right sub_eq_zero.mp

theorem irrational_parameter (t : ℚ) (h : t^2+4*t-4=0) : False := by
  apply no_sqrt_two ((t+2)/2)
  linear_combination h/4

end D19.Rational
