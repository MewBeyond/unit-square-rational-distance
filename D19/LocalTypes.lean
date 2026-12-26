import D19.SquareCounts

/-! Local algebra attached to every point of the computed singular loci.
We use the Jacobian criterion and complete-intersection adjunction in
the paper. This file certifies their explicit local inputs. -/

namespace D19.Square
variable {k : Type*} [Field k] [CharZero k]

/-- Exactly one vanishing root and an invertible diagonal block in
the remaining roots. Translation gives the actual nodal equation. -/
def Ordinary (i x y : k) (z : Roots k) : Prop :=
  ∃ j : V, x+i*y=alpha i j ∧ x-i*y=alpha (-i) j ∧ z j=0 ∧
    (∀ l, l≠j → 2*z l≠0) ∧
    (∀ U W Z : k, (z j+Z)^2-(x+i*y+U-alpha i j)*(x-i*y+W-alpha (-i) j)=Z^2-U*W)

theorem ordinary {i : k} (hi : i^2= -1) (p : RawAffine k) :
    Ordinary i p.val.1 p.val.2.1 p.val.2.2 := by
  obtain ⟨⟨x,y,z⟩,a,b⟩ := p
  have s := (equations hi x y z).mp a
  have r := (ranks hi x y z).mp b
  have hj : (-i)^2= -1 := by rwa [neg_sq]
  obtain ⟨j,hx,hy⟩ := (affine_criterion (injective hi) (injective hj) s).mp r
  have hz : z j=0 := by
    have e := s j
    simp [hx] at e
    exact e
  refine ⟨j,hx,hy,hz,?_,?_⟩
  · intro l hl
    apply mul_ne_zero twice_ne_zero
    intro eq
    change z l=0 at eq
    have e := s l
    rw [hx,hy,eq,zero_pow (by decide : (2:ℕ) ≠ 0)] at e
    rcases mul_eq_zero.mp e.symm with h|h
    · exact hl (injective hi (sub_eq_zero.mp h).symm)
    · exact hl (injective hj (sub_eq_zero.mp h).symm)
  · intro U W Z
    dsimp only
    rw [hx,hy,hz]
    ring

/-- On the eliminated boundary the local coordinates U,V and the discarded
quadric have an invertible triangular linear part in b,c,d. -/
def CanonNode (b c d : k) : Prop :=
  b^2=1 ∧ c^2=1 ∧ d^2=1 ∧ (-2*b)*(-2*c)*(2*d)≠0 ∧
    (∀ B C T : k, let U := 1-B^2
                  let W := 1-C^2
                  normCoord 1 B T^2 + normCoord 1 C T^2 - 4*T^2 =
                    U^2+W^2-4*T^2+2*(U+W)*T^2+2*T^4) ∧
    (∀ U W T : k, (2*U=0 ∧ 2*W=0 ∧ -8*T=0) ↔ U=0 ∧ W=0 ∧ T=0)

theorem canon_node (p : CanonBoundary k) :
    CanonNode p.val.1 p.val.2.1 p.val.2.2 := by
  obtain ⟨⟨b,c,d⟩,pt,rel⟩ := p
  have v : b^2=1 ∧ c^2=1 ∧ d^2=1 := by
    simpa using (canonical_infinity pt).mp rel
  have nb : b≠0 := by intro h; simp [h] at v
  have nc : c≠0 := by intro h; simp [h] at v
  have nd : d≠0 := by intro h; simp [h] at v
  refine ⟨v.1,v.2.1,v.2.2,?_,?_,fun _ _ _ => canon_local_hessian⟩
  · simp [mul_eq_zero,nb,nc,nd]
  · intro B C T
    simpa only [one_pow,mul_one] using canon_local_identity (1:k) B C T

/-- Derivative relations for the two exceptional quadrics. -/
def pairRelation (e a b c d p q : k) : Prop :=
  (p+q*(e-1))*a=0 ∧ (-p-q*e)*b=0 ∧ (-p+q)*c=0 ∧ p*d=0

theorem exceptional_smooth {e a b c d p q : k} (he : e^2= -1)
    (h : exceptional e a b c d) (nz : a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0)
    (dep : pairRelation e a b c d p q) : p=0 ∧ q=0 := by
  let D : V → k := vec 1 (-1) (-1) 1
  let z : V → k := vec a c b d
  refine diagonal_pencil D (ratios e) z ?_ (ratios_injective he) ?_ ?_ ?_
  · rintro ⟨(_|_),(_|_)⟩ <;> simp [D,vec]
  · rcases nz with h|h|h|h
    · exact ⟨(false,false),h⟩
    · exact ⟨(false,true),h⟩
    · exact ⟨(true,false),h⟩
    · exact ⟨(true,true),h⟩
  · simp only [Fintype.sum_prod_type,Fintype.sum_bool,D,z,vec]
    linear_combination h.1
  · rintro ⟨(_|_),(_|_)⟩ <;> simp only [ratios,D,z,vec]
    · linear_combination dep.1
    · linear_combination dep.2.1
    · linear_combination dep.2.2.1
    · linear_combination dep.2.2.2

def EllipticCone (e : k) : Prop :=
  e^2= -1 ∧ (-2*e)*2 - (0:k)*(-2*e) ≠ 0 ∧
    (∀ s Y T z p q : k, (s*z)^2-(1-p*(s^2*T))^2-(e+s^2*Y-q*(s^2*T))^2 =
      s^2*(z^2+2*p*T-2*e*(Y-q*T)-s^2*((p*T)^2+(Y-q*T)^2))) ∧
    (∀ a b c d : k, (∃ Y T : k, a^2-2*e*Y=0 ∧ b^2+2*T-2*e*Y=0 ∧
        c^2-2*e*(Y-T)=0 ∧ d^2+2*T-2*e*(Y-T)=0) ↔ exceptional e a b c d) ∧
    (∀ a b c d p q, exceptional e a b c d → (a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0) →
       pairRelation e a b c d p q → p=0 ∧ q=0)

theorem elliptic_cone (p : RawBoundary k) : EllipticCone p.val.1 := by
  have h : p.val.1^2= -1 := by
    have v := ((raw_infinity p.property.1).mp p.property.2).1
    linear_combination v
  exact ⟨h,raw_minor h,scaled_equation h,
    fun _ _ _ _ => ⟨leading_system _ _ _ _ _,leading_converse h⟩,
    fun _ _ _ _ _ _ => exceptional_smooth h⟩

def LocalTypes (i : k) : Prop :=
  (∀ p : RawAffine k, Ordinary i p.val.1 p.val.2.1 p.val.2.2) ∧
  (∀ p : CanonAffine k, let v := fromRoots p.val
                        Ordinary i v.1 v.2.1 v.2.2) ∧
  (∀ p : CanonBoundary k, CanonNode p.val.1 p.val.2.1 p.val.2.2) ∧
  (∀ p : RawBoundary k, EllipticCone p.val.1) ∧
  (∀ U V Z : k, (-V=0 ∧ -U=0 ∧ 2*Z=0) ↔ U=0 ∧ V=0 ∧ Z=0) ∧
  (∀ U W : k, (U*W)^2=U*(U*W^2) ∧
    (W≠0 → (U*W^2)*(1/W)^2=U ∧ (U*W^2)*(1/W)=U*W)) ∧
  (∀ n d g : ℤ, d=2*2 → n= -d → 2*g-2=(2+2-4)*d → n= -4 ∧ g=1) ∧
  (∀ m : ℤ, (-4)*m=4 → m= -1)

theorem types {i : k} (hi : i^2= -1) : LocalTypes i :=
  ⟨ordinary hi,fun p => ordinary hi (dropXY.symm p),canon_node,elliptic_cone,
    fun _ _ _ => node_hessian,blowup_chart,quartic_adjunction,discrepancy⟩

end D19.Square
