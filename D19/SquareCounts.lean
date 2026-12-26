import D19.SquareJacobian

/-! Disjoint charts T=1, T=0 with X=1 on the raw model or a=1 on the
eliminated model. The latter two normalizations are valid at rank drop. -/
namespace D19.Square

variable {k : Type*} [Field k] [CharZero k]

def isoChange {i : k} (hi : i^2= -1) :
    (k × k × Roots k) ≃ (k × k × Roots k) where
  toFun p := (p.1+i*p.2.1,p.1-i*p.2.1,p.2.2)
  invFun p := ((p.1+p.2.1)/2,(p.1-p.2.1)/(2*i),p.2.2)
  left_inv p := by
    have hn : i≠0 := by intro e; rw [e] at hi; norm_num at hi
    rcases p with ⟨x,y,z⟩
    simp only [Prod.mk.injEq,and_true]
    constructor <;> field_simp <;> ring
  right_inv p := by
    have hn : i≠0 := by intro e; rw [e] at hi; norm_num at hi
    rcases p with ⟨u,v,z⟩
    simp only [Prod.mk.injEq,and_true]
    constructor <;> field_simp <;> ring

def gridAffine {i : k} (hi : i^2= -1) :
    RawAffine k ≃ Node (alpha i) (alpha (-i)) :=
  Equiv.subtypeEquiv (isoChange hi) (fun _ => and_congr (equations hi _ _ _) (ranks hi _ _ _))

noncomputable def squareNodes {i h : k} (hi : i^2= -1) (hh : h^2=2) :
    Signs V ≃ RawAffine k :=
  (nodeEquiv (alpha i) (alpha (-i)) (injective hi) (injective (by rwa [neg_sq]))
    (dist h) (distances hi hh)).trans (gridAffine hi).symm

abbrev RawBoundary (k : Type*) [Field k] :=
  {p : k × k × k × k × k //
    raw 1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 0 ∧
    rawInfRel 1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2}
abbrev CanonBoundary (k : Type*) [Field k] :=
  {p : k × k × k // eliminated 1 p.1 p.2.1 p.2.2 0 ∧ propRows 1 p.1 p.2.1 p.2.2}

omit [CharZero k] in
theorem raw_normalize {x y a b c d : k} (h : raw x y a b c d 0) (r : rawInfRel x y a b c d)
    (nz : x≠0 ∨ y≠0 ∨ a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0) : x≠0 := by
  obtain ⟨eq,rfl,rfl,rfl,rfl⟩ := (raw_infinity h).mp r
  intro e
  simp [e] at eq
  simp [eq,e] at nz

noncomputable def rawBoundary {i : k} (hi : i^2= -1) : Bool ≃ RawBoundary k :=
  (isotropic_pair hi).trans {
    toFun := fun p => by
      have eq : raw 1 p.val 0 0 0 0 0 := by
        simp only [raw,sub_zero,p.property,zero_pow (by decide : (2:ℕ) ≠ 0),and_self]
      exact ⟨(p.val,0,0,0,0),eq,(raw_infinity eq).mpr ⟨p.property,rfl,rfl,rfl,rfl⟩⟩
    invFun := fun p => ⟨p.val.1,((raw_infinity p.property.1).mp p.property.2).1⟩
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨y,a,b,c,d⟩,h,r⟩
      obtain ⟨_,ha,hb,hc,hd⟩ := (raw_infinity h).mp r
      apply Subtype.ext
      change (y,0,0,0,0)=(y,a,b,c,d)
      exact Prod.ext rfl (Prod.ext ha.symm (Prod.ext hb.symm (Prod.ext hc.symm hd.symm)))
  }

/-- The concrete geometric counts require only a square root of -1 and of 2. -/
def Counts (k : Type*) [Field k] : Prop :=
  Nat.card (RawAffine k)=32 ∧ Nat.card (RawBoundary k)=2 ∧
  Nat.card (CanonAffine k)=32 ∧ Nat.card (CanonBoundary k)=8 ∧
  Nat.card (RawAffine k ⊕ RawBoundary k)=34 ∧ Nat.card (CanonAffine k ⊕ CanonBoundary k)=40

theorem counts {i h : k} (hi : i^2= -1) (hh : h^2=2) : Counts k := by
  have a := squareNodes hi hh
  have b := rawBoundary hi
  have c := a.trans dropXY
  have d : (Bool × Bool × Bool) ≃ CanonBoundary k := infinityEquiv
  have ha : Nat.card (RawAffine k)=32 := by
    rw [← Nat.card_congr a,Nat.card_eq_fintype_card,sign_count]
    simp [V]
  have hb : Nat.card (RawBoundary k)=2 := by
    rw [← Nat.card_congr b,Nat.card_eq_fintype_card]; decide
  have hc : Nat.card (CanonAffine k)=32 := by rw [← Nat.card_congr dropXY,ha]
  have hd : Nat.card (CanonBoundary k)=8 := by
    rw [← Nat.card_congr d,Nat.card_eq_fintype_card]; decide
  refine ⟨ha,hb,hc,hd,?_,?_⟩
  · rw [← Nat.card_congr (Equiv.sumCongr a b),Nat.card_sum,Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card,sign_count]
    simp [V]
  · rw [← Nat.card_congr (Equiv.sumCongr c d),Nat.card_sum,Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card,sign_count]
    simp [V]

end D19.Square
