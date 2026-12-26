import D19.Rational
import Mathlib.Tactic.IntervalCases

/-! Elementary square-class descent using only arithmetic of integers and rationals. -/
namespace D19.Rational

theorem integral_root {z : ℚ} {b : ℤ} (h : z^2=(b:ℚ)) : (z.num:ℚ)=z := by
  have hd := congrArg Rat.den h
  rw [Rat.den_pow,Rat.den_intCast] at hd
  exact (Rat.den_eq_one_iff z).mp ((Nat.pow_left_inj (n:=2) (by decide)).mp (by rw [hd,one_pow]))

theorem fraction {x : ℚ} (hx : 0<x) :
    ∃ n d : ℕ, 0<n ∧ 0<d ∧ n.Coprime d ∧ x*d=n := by
  have h := Rat.num_pos.mpr hx
  refine ⟨x.num.natAbs,x.den,by omega,x.den_pos,x.reduced,?_⟩
  have h₀ : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  have h₁ : ((x.num.natAbs:ℕ):ℚ)=x.num := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg h.le]
  rw [h₁, (div_eq_iff h₀).mp x.num_div_den]

/-- If n*f=v² then n=g*s² with g dividing f, without factoring n or f. -/
theorem extract {n f v : ℕ} (hn : 0<n) (h : n*f=v^2) :
    ∃ g s : ℕ, 0<g ∧ n=g*s^2 ∧ g ∣ f := by
  let d := n.gcd v
  have hd : 0<d := Nat.gcd_pos_of_pos_left v hn
  let s := n/d
  let u := v/d
  have co : s.Coprime u := Nat.coprime_div_gcd_div_gcd hd
  have dn : n=d*s := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n v)).symm
  have dv : v=d*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n v)).symm
  have hs : 0<s := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at dn; omega)
  have reduced : s*f=d*u^2 := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [dn,dv] at h
    calc
      d*(s*f) = d*s*f := by ring
      _ = (d*u)^2 := h
      _ = d*(d*u^2) := by ring
  have sd : s ∣ d := (co.pow_right 2).dvd_of_dvd_mul_right (by
    rw [← reduced]; exact dvd_mul_right _ _)
  obtain ⟨g,hg⟩ := sd
  have g0 : 0<g := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hg; omega)
  refine ⟨g,s,g0,by rw [dn,hg]; ring, u^2,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hs
  rw [reduced,hg]; ring

/-- The common factor of n*d and n²+A*n*d+B*d² divides B. -/
theorem class_dvd {n d g b : ℕ} (a : ℤ) (co : n.Coprime d)
    (h : g ∣ n*d) (f : (g:ℤ) ∣ (n:ℤ)^2+a*n*d+b*(d:ℤ)^2) : g ∣ b := by
  have h₀ : (g:ℤ) ∣ (n:ℤ)*d := by exact_mod_cast h
  have gn : (g:ℤ) ∣ (n:ℤ)^3 := by
    convert dvd_sub (dvd_mul_of_dvd_left f (n:ℤ))
      (dvd_mul_of_dvd_left h₀ (a*(n:ℤ)+b*d)) using 1
    ring
  have gd : (g:ℤ) ∣ (d:ℤ)^3*b := by
    convert dvd_sub (dvd_mul_of_dvd_left f (d:ℤ))
      (dvd_mul_of_dvd_left h₀ ((n:ℤ)+a*d)) using 1
    ring
  have gn' : g ∣ n^3 := by exact_mod_cast gn
  have gd' : g ∣ d^3*b := by exact_mod_cast gd
  have cop := Nat.Coprime.coprime_dvd_left gn' (co.pow_left 3)
  exact (cop.pow_right 3).dvd_of_dvd_mul_left gd'

theorem square_class {x y : ℚ} (a : ℤ) (b : ℕ) (hx : 0<x)
    (hy : y^2=x*(x^2+a*x+b)) :
    ∃ g : ℕ, 0<g ∧ g ∣ b ∧ ∃ s : ℚ, x=g*s^2 := by
  obtain ⟨n,d,hn,hd,co,frac⟩ := fraction hx
  let F : ℤ := (n:ℤ)^2+a*n*d+b*(d:ℤ)^2
  let Y : ℚ := y*(d:ℚ)^2
  have field : Y^2 = ((n:ℚ)*d)*F := by
    unfold Y F
    push_cast
    rw [mul_pow,hy,← frac]
    ring
  have int : Y^2 = (((n:ℤ)*d*F:ℤ):ℚ) := by push_cast; exact field
  have eq : (n:ℤ)*d*F = Y.num^2 := by
    have h : (Y.num:ℚ)^2 = (n:ℚ)*d*F := by rw [integral_root int]; exact field
    exact_mod_cast h.symm
  have eq' : n*d*F.natAbs = Y.num.natAbs^2 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs eq
  obtain ⟨g,s,hg,ns,gF⟩ := extract (Nat.mul_pos hn hd) eq'
  have gf : (g:ℤ) ∣ F := Int.natAbs_dvd_natAbs.mp (by simpa)
  have gb := class_dvd (b:=b) a co (show g ∣ n*d by rw [ns]; exact dvd_mul_right _ _) gf
  refine ⟨g,hg,gb,(s:ℚ)/d,?_⟩
  have h₀ : (d:ℚ)≠0 := by positivity
  have h₁ : (n:ℚ)*d=g*(s:ℚ)^2 := by exact_mod_cast ns
  field_simp
  linear_combination h₁ + (d:ℚ)*frac

theorem square_positive {x y : ℚ} (a : ℕ) (hx : 0<x)
    (h : y^2=x*(x^2+a*x+1)) : ∃ z : ℚ, 0<z ∧ x=z^2 := by
  obtain ⟨g,_,hg,s,hs⟩ := square_class (x:=x) (y:=y) (a:ℤ) 1 hx (by simpa)
  rw [Nat.dvd_one.mp hg] at hs
  norm_num at hs
  rcases lt_trichotomy s 0 with h|h|h
  · exact ⟨-s,neg_pos.mpr h,by simpa only [neg_sq]⟩
  · rw [h] at hs; norm_num at hs; linarith
  · exact ⟨s,h,hs⟩

end D19.Rational
