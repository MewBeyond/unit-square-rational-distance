import D19.SquareClass

/-! A quartic descent for the two gaps. Inversion of the starting parameter
preserves its height and permits descent with a positive preimage. -/
namespace D19.Rational

def Quartic (a : ℕ) (w u : ℚ) : Prop := u^2=w^4+a*w^2+1

def large (a : ℕ) (w u : ℚ) : ℚ := a+2*w^2+2*u

theorem pos_root {x y : ℚ} (h : 0<x) (s : x=y^2) : ∃ v : ℚ, 0<v ∧ x=v^2 := by
  rcases lt_trichotomy y 0 with t|t|t
  · exact ⟨-y,neg_pos.mpr t,by simpa only [neg_sq]⟩
  · rw [t] at s; norm_num at s; linarith
  · exact ⟨y,t,s⟩

theorem quartic_of_positive {x y : ℚ} (a : ℕ) (hx : 0<x)
    (eqn : y^2=x*(x^2+a*x+1)) : ∃ w u : ℚ, 0<w ∧ 0<u ∧ Quartic a w u := by
  obtain ⟨w,hw,rfl⟩ := square_positive a hx eqn
  have hv : w^4+a*w^2+1 = (y/w)^2 := by
    rw [div_pow,eqn,mul_div_cancel_left₀ _ (pow_ne_zero 2 hw.ne')]; ring
  obtain ⟨u,hu,hs⟩ := pos_root (by positivity) hv
  exact ⟨w,u,hw,hu,hs.symm⟩

def Cases (a b : ℕ) : Prop := (a=3 ∧ b=5) ∨ (a=6 ∧ b=32)

theorem pair_arith {a b : ℕ} (hc : Cases a b) :
    0<b ∧ b≤32 ∧ 2<a ∧ (a:ℚ)^2-4=b ∧ ∃ m : ℚ, (a:ℚ)-2=m^2 := by
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨by decide,by decide,by decide,by norm_num,1,by norm_num⟩
  · exact ⟨by decide,by decide,by decide,by norm_num,2,by norm_num⟩

theorem class_choice {a b g : ℕ} (hc : Cases a b) (hg : g ∣ b) :
    (∃ z : Fin 7, g=z.val^2) ∨ (∃ z : Fin 7, b=g*z.val^2) := by
  have hi := Nat.le_of_dvd (pair_arith hc).1 hg
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> interval_cases g <;>
    first | exact absurd hg (by decide) | decide

/-- Exactly the alternative needed for the two small discriminants. -/
theorem either_square {a b : ℕ} (hc : Cases a b)
    {X Z w : ℚ} (hx : 0<X) (prod : X*Z=b) (sum : X+Z=2*a+4*w^2) :
    (∃ L : ℚ, X=L^2) ∨ (∃ L : ℚ, Z=L^2) := by
  have h : (2*w*X)^2=X*(X^2+((-(2:ℤ)*a:ℤ):ℚ)*X+b) := by
    push_cast
    linear_combination X*prod-X^2*sum
  obtain ⟨g,hg,hd,s,hs⟩ := square_class _ _ hx h
  rcases class_choice hc hd with ⟨z,hz⟩ | ⟨z,hz⟩
  · left; refine ⟨z.val*s,?_⟩
    rw [hs,hz]; push_cast; ring
  · right
    have sn : s≠0 := by intro e; rw [e] at hs; norm_num at hs; linarith
    refine ⟨z.val/s,?_⟩
    apply mul_left_cancel₀ hx.ne'
    rw [prod,hs,hz]
    push_cast
    field_simp

theorem invert_quartic {a : ℕ} {w u : ℚ} (hw : 0<w) (q : Quartic a w u) :
    Quartic a (1/w) (u/w^2) := by
  unfold Quartic at *
  field_simp
  linear_combination q

/-- A square for the smaller root gives a square for the larger root
after inversion. The identity uses a-2=m². -/
theorem choose_large {a b : ℕ} (hc : Cases a b) {w u : ℚ} (hw : 0<w) (hu : 0<u)
    (q : Quartic a w u) :
    ∃ t v L : ℚ, (t=w ∨ t=1/w) ∧ 0<t ∧ 0<v ∧ Quartic a t v ∧
      0<L ∧ large a t v=L^2 := by
  obtain ⟨hb,_,_,disc,m,hm⟩ := pair_arith hc
  let Z := (a:ℚ)+2*w^2-2*u
  have pos : 0<large a w u := by unfold large; positivity
  have prod : large a w u*Z=b := by
    unfold large Z
    unfold Quartic at q
    linear_combination disc-4*q
  have sum : large a w u+Z=2*a+4*w^2 := by unfold large Z; ring
  rcases either_square hc pos prod sum with ⟨L,hL⟩|⟨L,hL⟩
  · obtain ⟨l,hl,hl'⟩ := pos_root pos hL
    exact ⟨w,u,l,Or.inl rfl,hw,hu,q,hl,hl'⟩
  · have h₀ : L≠0 := by
      intro e
      rw [hL,e] at prod
      have h' : (0:ℚ)<b := by exact_mod_cast hb
      norm_num at prod; linarith
    have alg : Z*large a (1/w) (u/w^2)*w^2 = ((a:ℚ)-2)*(u-w^2+1)^2 := by
      unfold Z large
      unfold Quartic at q
      field_simp
      linear_combination -((a:ℚ)+2)*q
    have eq : large a (1/w) (u/w^2) = (m*(u-w^2+1)/(L*w))^2 := by
      rw [hL,hm] at alg
      field_simp
      linear_combination alg
    obtain ⟨l,hl,hl'⟩ := pos_root (by unfold large; positivity) eq
    exact ⟨1/w,u/w^2,l,Or.inr rfl,by positivity,by positivity,invert_quartic hw q,hl,hl'⟩

/-- Descend with positive coordinates, in a form suited to a height comparison. -/
theorem positive_step {a b : ℕ} (hc : Cases a b) {w u : ℚ} (hw : 0<w) (hu : 0<u)
    (q : Quartic a w u) :
    ∃ t z v : ℚ, (t=w ∨ t=1/w) ∧ 1<z ∧ 0<v ∧ Quartic a z v ∧
      2*t*z*v=z^4-1 := by
  obtain ⟨t,y,L,ht,ht₀,hy,eq,hL,sq⟩ := choose_large hc hw hu q
  unfold Quartic at eq
  unfold large at sq
  let X := t^2+y+t*L
  have h₁ : 1<y := by nlinarith [show 0<t^4 by positivity,show 0≤(a:ℚ)*t^2 by positivity]
  have hx : 1<X := by unfold X; nlinarith [mul_pos ht₀ hL]
  have inv : X*(t^2+y-t*L)=1 := by
    unfold X
    linear_combination eq+t^2*sq
  have hel : (X*L)^2=X*(X^2+a*X+1) := by
    have e : t^2+y-t*L=L^2-a-X := by unfold X; linarith
    rw [e] at inv
    linear_combination X*inv
  obtain ⟨z,hz,zz⟩ := square_positive a (by linarith : 0<X) hel
  have hz₁ : 1<z := by nlinarith
  have diff : X-(t^2+y-t*L)=2*t*L := by unfold X; ring
  have factor : X^2-1=2*t*X*L := by linear_combination inv+X*diff
  refine ⟨t,z,z*L,ht,hz₁,by positivity,?_,?_⟩
  · have e := mul_left_cancel₀ (by linarith : X≠0)
      (show X*(X*L^2)=X*(X^2+a*X+1) by linear_combination hel)
    unfold Quartic
    rw [zz] at e
    linear_combination e
  · rw [zz] at factor
    linear_combination -factor

end D19.Rational
