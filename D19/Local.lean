import D19.Infinity

/-! Local equations, ordinary double points and the elliptic exceptional curves. -/
namespace D19
variable {k : Type*} [Field k]

/-- The quotient by simultaneous negation has coordinates u,v,z. -/
theorem diagonal_sign_quotient (s t : k) :
    (s*t)^2 = s^2*t^2 ∧ ((-s)^2,(-t)^2,(-s)*(-t)) = (s^2,t^2,s*t) := by
  simp [mul_pow]

/-- Nondegeneracy of the Hessian of z^2-uv via its polar map. -/
theorem node_hessian [CharZero k] {u v z : k} :
    (-v=0 ∧ -u=0 ∧ 2*z=0) ↔ u=0 ∧ v=0 ∧ z=0 := by
  simp [mul_eq_zero,and_left_comm]

theorem blowup_chart (u w : k) :
    (u*w)^2 = u*(u*w^2) ∧ (w≠0 → (u*w^2)*(1/w)^2=u ∧ (u*w^2)*(1/w)=u*w) := by
  refine ⟨by ring,fun hw => ?_⟩
  constructor <;> field_simp

theorem canon_local_identity (a b c t : k) :
    let U := a^2-b^2
    let V := a^2-c^2
    normCoord a b t ^ 2 + normCoord a c t ^ 2 - 4*t^2*a^2 =
      U^2 + V^2 - 4*a^2*t^2 + 2*(U+V)*t^2 + 2*t^4 := by
  unfold normCoord
  ring

theorem canon_local_hessian [CharZero k] {u v t : k} :
    (2*u=0 ∧ 2*v=0 ∧ -8*t=0) ↔ u=0 ∧ v=0 ∧ t=0 := by
  simp [mul_eq_zero]

/-- Two independent rows at [1:e:0:...:0]. The matrix is in y,t. -/
theorem raw_minor [CharZero k] {e : k} (he : e^2 = -1) :
    (-2*e)*2 - (0:k)*(-2*e) ≠ 0 := by
  have ne : e ≠ 0 := by intro h; rw [h] at he; norm_num at he
  simp [mul_eq_zero,ne]

def exceptional (e a b c d : k) : Prop :=
  a^2-b^2-c^2+d^2=0 ∧ e*(a^2-b^2)-(a^2-c^2)=0

/-- The actual scaled equation before setting the exceptional parameter s to zero. -/
theorem scaled_equation {e : k} (he : e^2 = -1) (s Y T z p q : k) :
    (s*z)^2-(1-p*(s^2*T))^2-(e+s^2*Y-q*(s^2*T))^2 =
    s^2*(z^2+2*p*T-2*e*(Y-q*T)-s^2*((p*T)^2+(Y-q*T)^2)) := by
  linear_combination -he

theorem leading_system (e a b c d : k) :
    (∃ Y T : k, a^2-2*e*Y=0 ∧ b^2+2*T-2*e*Y=0 ∧
        c^2-2*e*(Y-T)=0 ∧ d^2+2*T-2*e*(Y-T)=0) →
    exceptional e a b c d := by
  rintro ⟨Y,T,ha,hb,hc,hd⟩
  constructor
  · linear_combination ha-hb-hc+hd
  · linear_combination (e-1)*ha - e*hb + hc

theorem leading_converse [CharZero k] {e a b c d : k} (he : e^2 = -1)
    (h : exceptional e a b c d) :
    ∃ Y T : k, a^2-2*e*Y=0 ∧ b^2+2*T-2*e*Y=0 ∧
        c^2-2*e*(Y-T)=0 ∧ d^2+2*T-2*e*(Y-T)=0 := by
  refine ⟨-e*a^2/2,(a^2-b^2)/2,?_,?_,?_,?_⟩
  · linear_combination a^2*he
  · linear_combination a^2*he
  · linear_combination a^2*he+h.2
  · linear_combination a^2*he+h.2+h.1

/-- A diagonal pencil with distinct coefficient ratios has smooth base intersection. -/
theorem diagonal_pencil {ι : Type*} [Fintype ι] (D L z : ι → k)
    (units : ∀ i, D i ≠ 0) (inj : Function.Injective L)
    (nz : ∃ i, z i ≠ 0) (base : (∑ i, D i*z i^2)=0)
    {p q : k} (dep : ∀ i, (p+q*L i)*D i*z i=0) : p=0 ∧ q=0 := by
  obtain ⟨i,hi⟩ := nz
  have atnz (j : ι) (hj : z j ≠ 0) : p+q*L j=0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp (dep j)).resolve_right hj)).resolve_right (units j)
  have h₁ := atnz i hi
  have hq : q=0 := by
    by_contra hq
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at base
    · exact mul_ne_zero (units i) (pow_ne_zero 2 hi) base
    · intro j _ hji
      by_cases hj : z j=0
      · simp [hj]
      exfalso
      apply hji
      apply inj
      apply mul_left_cancel₀ hq
      linear_combination atnz j hj - h₁
  rw [hq,zero_mul,add_zero] at h₁
  exact ⟨h₁,hq⟩

def ratios (e : k) : Bool × Bool → k
  | (false,false) => e-1
  | (false,true) => e
  | (true,false) => -1
  | (true,true) => 0

theorem ratios_injective [CharZero k] {e : k} (he : e^2 = -1) :
    Function.Injective (ratios e) := by
  have h0 : e≠0 := by intro h; rw [h] at he; norm_num at he
  have h1 : e≠1 := by intro h; rw [h] at he; norm_num at he
  have hn : e≠-1 := by intro h; rw [h] at he; norm_num at he
  have t0 : e-1≠0 := sub_ne_zero.mpr h1
  have t1 : e-1≠-1 := by intro h; apply h0; linear_combination h
  have t2 : e-1≠e := by
    intro h
    apply (one_ne_zero : (1:k)≠0)
    linear_combination -h
  rintro ⟨(_|_),(_|_)⟩ ⟨(_|_),(_|_)⟩ <;>
    simp [ratios,h0,hn,t0,t1,t2,Ne.symm h0,Ne.symm hn,Ne.symm t0,Ne.symm t1,Ne.symm t2]

end D19
