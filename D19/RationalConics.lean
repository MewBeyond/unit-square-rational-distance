import D19.Parity

/-! Passing from the equations of the extra conics to the rational obstructions. -/
namespace D19.Rational

def common (x y : ℚ) (t : ℕ) : Prop :=
  0<t ∧ ∃ A B : ℤ, t*x=A ∧ t*y=B

theorem scaled (x : ℚ) : (x.den:ℚ)*x=x.num := by
  have hn : (x.den:ℚ)≠0 := by exact_mod_cast x.den_ne_zero
  rw [mul_comm]
  exact ((div_eq_iff hn).mp x.num_div_den).symm

theorem primitive_pair (x y : ℚ) :
    ∃ (t : ℕ) (A B : ℤ), 0<t ∧ t*x=A ∧ t*y=B ∧ ¬(A%2=0 ∧ B%2=0 ∧ (t:ℤ)%2=0) := by
  classical
  have h : ∃ t, common x y t := by
    refine ⟨x.den*y.den,Nat.mul_pos x.den_pos y.den_pos,x.num*y.den,(x.den:ℤ)*y.num,?_,?_⟩
    · push_cast; linear_combination (y.den:ℚ)*scaled x
    · push_cast; linear_combination (x.den:ℚ)*scaled y
  let t := Nat.find h
  obtain ⟨h₀,A,B,hx,hy⟩ : common x y t := Nat.find_spec h
  refine ⟨t,A,B,h₀,hx,hy,?_⟩
  rintro ⟨ha,hb,ht⟩
  have e : (t:ℚ)=2*((t/2:ℕ):ℚ) := by exact_mod_cast (show t=2*(t/2) by omega)
  have a : (A:ℚ)=2*((A/2:ℤ):ℚ) := by exact_mod_cast (show A=2*(A/2) by omega)
  have b : (B:ℚ)=2*((B/2:ℤ):ℚ) := by exact_mod_cast (show B=2*(B/2) by omega)
  rw [e,a] at hx
  rw [e,b] at hy
  have less : common x y (t/2) := ⟨by omega,A/2,B/2,by linarith,by linarith⟩
  have bound : t≤t/2 := Nat.find_min' h less
  omega

theorem lift_norm {x y z : ℚ} {A B : ℤ} {t : ℕ} (eq : z^2=x^2+y^2)
    (a : t*x=A) (b : t*y=B) : ∃ D : ℤ, D^2=A^2+B^2 := by
  have he : ((t:ℚ)*z)^2=(((A^2+B^2):ℤ):ℚ) := by
    push_cast
    rw [← a,← b,mul_pow,eq]; ring
  have hv := integral_root he
  refine ⟨((t:ℚ)*z).num,?_⟩
  have ht : (((t:ℚ)*z).num:ℚ)^2=(((A^2+B^2):ℤ):ℚ) := by rw [hv]; exact he
  exact_mod_cast ht

theorem no_ellipse {x y a b c d : ℚ} (p : raw x y a b c d 1)
    (ellipse : (x+y-1)^2+2*(x-y)^2=2) : False := by
  obtain ⟨t,A,B,_,hx,hy,prim⟩ := primitive_pair x y
  have hx' : t*(x-1)=((A-t:ℤ):ℚ) := by push_cast; linarith
  have hy' : t*(y-1)=((B-t:ℤ):ℚ) := by push_cast; linarith
  obtain ⟨z,hz⟩ := lift_norm p.1 hx hy
  obtain ⟨w,hw⟩ := lift_norm p.2.1 hx' hy
  obtain ⟨v,hv⟩ := lift_norm p.2.2.1 hx hy'
  obtain ⟨u,hu⟩ := lift_norm p.2.2.2 hx' hy'
  apply extra_diagonal prim hz hw hv hu
  have h : ((A:ℚ)+B-t)^2+2*((A:ℚ)-B)^2=2*(t:ℚ)^2 := by
    rw [← hx,← hy]
    linear_combination (t:ℚ)^2*ellipse
  exact_mod_cast h

/-- A coefficient from a quadratic extension, with no choice of embedding. -/
def member (c d x y : ℚ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (z : K),
    z^2+(c:K)*z+d=0 ∧ (x:K)=z*y

theorem split_member {c d x y : ℚ} (irr : ∀ z : ℚ, z^2+c*z+d=0 → False)
    (mem : member c d x y) : y=0 ∧ x=0 := by
  obtain ⟨K,_,_,z,q,h⟩ := mem
  by_cases hy : y=0
  · subst y; simp at h; exact ⟨rfl,h⟩
  · have yn : (y:K)≠0 := by exact_mod_cast hy
    have e : z=((x/y:ℚ):K) := by rw [Rat.cast_div,h,mul_div_cancel_right₀ _ yn]
    rw [e] at q
    exfalso
    exact irr (x/y) (by exact_mod_cast q)

theorem edge_conic {x y : ℚ}
    (h : member 4 (-4) (y^2-1) (x^2-x+y^2-1)) : x=0 ∨ x=1 := by
  obtain ⟨a,b⟩ := split_member (fun z hz => irrational_parameter z (by linarith)) h
  exact extra_edge a b

theorem imaginary_circle {x y : ℚ}
    (h : member 0 1 (x^2-x+y^2-2*y) y) : y=0 :=
  (split_member (fun z _ => by nlinarith [sq_nonneg z]) h).1

/-- The two conjugate quartics with a node at (1,1). -/
def extra_quartic (x y : ℚ) : Prop :=
  let z := (x^2+y^2)/2
  let s := x+y
  member 4 (-4) (4*(z-1)^2+s^2-4*z) (2*(2*(z-1)^2+(z+1)*s-4*z))

theorem quartic_elimination {s z : ℚ}
    (f : 4*(z-1)^2+s^2-4*z=0) (g : 2*(z-1)^2+(z+1)*s-4*z=0) :
    z=1 ∨ s^2=2*z := by
  have e : 4*(z-2)*(z-1)^2*(2*z-1)=0 := by
    linear_combination (z+1)^2*f - ((z+1)*s-(2*(z-1)^2-4*z))*g
  simp only [mul_eq_zero,pow_eq_zero_iff (by decide : 2≠0),sub_eq_zero] at e
  rcases e with ((h|h)|h)|h
  · norm_num at h
  · right; rw [h] at f ⊢; linarith
  · exact Or.inl h
  · right
    have hz : z=1/2 := by linarith
    rw [hz] at f ⊢; linarith

theorem no_extra_quartic {x y a b c d : ℚ} (p : raw x y a b c d 1)
    (h : extra_quartic x y) : False := by
  obtain ⟨hg,hf⟩ := split_member (fun z hz => irrational_parameter z (by linarith)) h
  rcases quartic_elimination hf (by linarith) with h|h
  · exact no_sqrt_two a (by linarith [p.1])
  · have ez : x*y=0 := by linarith
    rcases mul_eq_zero.mp ez with hx|hy
    · rw [hx] at p
      exact no_gap (Or.inl rfl) (t:=y) (w:=b) (z:=d)
        (by linarith [p.2.1]) (by norm_num; linarith [p.2.2.2])
    · rw [hy] at p
      exact no_edge p

end D19.Rational
