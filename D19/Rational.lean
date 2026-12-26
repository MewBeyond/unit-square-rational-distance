import D19.Plane

/-! Rational points on the distinguished graphs. -/
namespace D19.Rational

theorem even_of_square {n : ℕ} (h : 2 ∣ n^2) : 2 ∣ n := by
  by_contra ho
  let m := n/2
  have e : n=2*m+1 := by unfold m; omega
  have eo : n^2=2*(2*m^2+2*m)+1 := by rw [e]; ring
  omega

theorem no_sqrt_two (z : ℚ) : z^2≠2 := by
  intro hz
  have hd : (z.den : ℚ)≠0 := by exact_mod_cast z.den_ne_zero
  have he : (z.num:ℚ)^2=2*(z.den:ℚ)^2 := by
    have h := z.num_div_den
    have e := (div_eq_iff hd).mp h
    rw [e,mul_pow,hz]
  have hi : z.num^2=2*(z.den:ℤ)^2 := by exact_mod_cast he
  have hn : z.num.natAbs^2=2*z.den^2 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hi
  have hu := even_of_square (n:=z.num.natAbs) ⟨z.den^2,hn⟩
  have hv : 2 ∣ z.den := by
    obtain ⟨m,hm⟩ := hu
    apply even_of_square
    refine ⟨m^2,?_⟩
    rw [hm] at hn
    nlinarith
  have bad := Nat.dvd_gcd hu hv
  have red : z.num.natAbs.gcd z.den=1 := z.reduced
  rw [red] at bad
  omega

theorem twice_square {u v : ℚ} (h : u^2=2*v^2) : v=0 := by
  by_contra hv
  apply no_sqrt_two (u/v)
  rw [div_pow,h,mul_div_cancel_right₀ _ (pow_ne_zero _ hv)]

theorem diagonal {x a d : ℚ} (ha : a^2=x^2+x^2)
    (hd : d^2=(x-1)^2+(x-1)^2) : False := by
  have h₁ := twice_square (u:=a) (v:=x) (by linarith)
  have h₂ := twice_square (u:=d) (v:=x-1) (by linarith)
  linarith

theorem circumcircle {x y a b c d : ℚ} (p : raw x y a b c d 1)
    (h : x^2+y^2=x+y) : False := by
  obtain ⟨ha,hb,hc,hd⟩ := p
  have a2 : a^2=x+y := ha.trans h
  have d2 : d^2=2-x-y := by linarith
  have b2 : b^2=1-x+y := by linarith
  have e : (a*d)^2=(x-y)^2 := by
    rw [mul_pow,a2,d2]
    linear_combination -2*h
  have eb : b=0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with s|s
    · exact twice_square (u:=a-d) (by linarith)
    · exact twice_square (u:=a+d) (by linarith)
  rw [eb] at hb
  have hx : x-1=0 := by nlinarith [sq_nonneg y]
  have hy : y=0 := by nlinarith [sq_nonneg (x-1)]
  apply no_sqrt_two c
  rw [hc,show x=1 by linarith,hy]; norm_num

theorem corner_circle {x y b c : ℚ} (hb : b^2=(x-1)^2+y^2)
    (hc : c^2=x^2+(y-1)^2) (h : x^2+y^2=1) : False := by
  have b2 : b^2=2-2*x := by linarith
  have c2 : c^2=2-2*y := by linarith
  have bn : b ≠ 0 := by
    intro e; rw [e] at hb
    have hy : y=0 := by nlinarith [sq_nonneg (x-1)]
    exact no_sqrt_two c (by linarith)
  let w := 2*y/b
  have bw : b*w=2*y := mul_div_cancel₀ _ bn
  have w2 : w^2=4-b^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 bn)
    rw [← mul_pow,bw,b2]
    linear_combination 4*h
  have cn := twice_square (u:=b-w) (v:=c) (by linarith)
  rw [cn] at hc
  have hx : x=0 := by nlinarith [sq_nonneg (y-1)]
  exact no_sqrt_two b (by linarith)

def cubic (m x y : ℚ) := y^2=x^3+(m^2+2)*x^2+x

/-- Choosing opposite signs of the two hypotenuses gives a positive abscissa. -/
theorem gap_map {t m w z : ℚ} (a : w^2=t^2+1) (b : z^2=(t-m)^2+1)
    (pos : 0<t+w) (neg : t-m+z<0) : ∃ X Y : ℚ, cubic m X Y ∧ 0<X := by
  let u := t+w
  let v := t-m+z
  have e₁ : u^2-2*t*u=1 := by unfold u; linear_combination a
  have e₂ : v^2-2*(t-m)*v=1 := by unfold v; linear_combination b
  have v0 : v≠0 := neg.ne
  let n := u/v
  have nv : n*v=u := div_mul_cancel₀ _ v0
  have hn : n<0 := div_neg_of_pos_of_neg pos neg
  rw [← nv] at e₁
  have gap : n*(n-1)*v^2-2*m*n*v+n-1=0 := by linear_combination e₁ - n*e₂
  refine ⟨-n,n*((n-1)*v-m),?_,neg_pos.mpr hn⟩
  unfold cubic; linear_combination n*(n-1)*gap

end D19.Rational
