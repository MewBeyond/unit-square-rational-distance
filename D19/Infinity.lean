import D19.Affine

/-! Homogeneous Jacobian equations at t=0. Factors of 2 and 4 are units. -/
namespace D19
variable {k : Type*} [Field k]

def rawInfRel (x y a b c d : k) : Prop :=
  ∃ l m n p : k, (l≠0 ∨ m≠0 ∨ n≠0 ∨ p≠0) ∧
    l*a=0 ∧ m*b=0 ∧ n*c=0 ∧ p*d=0 ∧
    (l+m+n+p)*x=0 ∧ (l+m+n+p)*y=0 ∧ m*x+n*y+p*(x+y)=0

theorem raw_infinity {x y a b c d : k} (q : raw x y a b c d 0) :
    rawInfRel x y a b c d ↔ x^2+y^2=0 ∧ a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  obtain ⟨ha,hb,hc,hd⟩ := q
  simp only [sub_zero] at hb hc hd
  constructor
  · rintro ⟨l,m,n,p,hn,la,mb,nc,pd,_⟩
    have e : x^2+y^2=0 := by
      rcases hn with hl|hm|hn|hp
      · rw [← ha, (mul_eq_zero.mp la).resolve_left hl]; simp
      · rw [← hb, (mul_eq_zero.mp mb).resolve_left hm]; simp
      · rw [← hc, (mul_eq_zero.mp nc).resolve_left hn]; simp
      · rw [← hd, (mul_eq_zero.mp pd).resolve_left hp]; simp
    simp [e] at ha hb hc hd
    exact ⟨e,ha,hb,hc,hd⟩
  · rintro ⟨_,rfl,rfl,rfl,rfl⟩
    exact ⟨1,-1,-1,1,Or.inl one_ne_zero,by simp; ring⟩

noncomputable def isotropic_pair [CharZero k] {i : k} (hi : i^2= -1) :
    Bool ≃ {y : k // (1:k)^2+y^2=0} := by
  let f : Bool → {y : k // (1:k)^2+y^2=0} :=
    fun b => ⟨signed i b, by rw [signed_sq,hi]; ring⟩
  have nz : i ≠ 0 := by intro hz; rw [hz] at hi; norm_num at hi
  refine Equiv.ofBijective f ⟨fun _ _ e => signed_inj nz (congrArg Subtype.val e),?_⟩
  rintro ⟨y,h⟩
  obtain ⟨b,hb⟩ := signed_surj (show y^2=i^2 by linear_combination h - hi)
  exact ⟨b, Subtype.ext hb⟩

/-- If the nonzero quadric row spans both rows, the second has this multiplier. -/
def propRows (a b c d : k) : Prop :=
  ∃ l : k, a*((a^2-b^2)+(a^2-c^2)-l)=0 ∧ b*(a^2-b^2-l)=0 ∧
    c*(a^2-c^2-l)=0 ∧ d*l=0

theorem canonical_infinity [CharZero k] {a b c d : k} (p : eliminated a b c d 0) :
    propRows a b c d ↔ b^2=a^2 ∧ c^2=a^2 ∧ d^2=a^2 := by
  obtain ⟨hg,hf⟩ := p
  simp only [normCoord,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero,zero_mul] at hf
  constructor
  · rintro ⟨l,la,lb,lc,ld⟩
    let U := a^2-b^2
    let V := a^2-c^2
    change U^2 + V^2 = 0 at hf
    have eq : U=V := by
      by_cases hu : U=0
      · rw [hu] at hf; simp at hf; exact hu.trans hf.symm
      have hv : V≠0 := by
        intro hev; rw [hev] at hf; simp at hf; exact hu hf
      have nsum : U+V ≠ 0 := by
        intro he
        apply mul_ne_zero twice_ne_zero (pow_ne_zero 2 hu)
        linear_combination hf + (U-V)*he
      rcases mul_eq_zero.mp ld with hd|hl
      · have nb : b ≠ 0 := by
          intro h; apply hv; unfold V; rw [hd,h] at hg; linear_combination hg
        have nc : c ≠ 0 := by
          intro h; apply hu; unfold U; rw [hd,h] at hg; linear_combination hg
        exact (sub_eq_zero.mp ((mul_eq_zero.mp lb).resolve_left nb)).trans
          (sub_eq_zero.mp ((mul_eq_zero.mp lc).resolve_left nc)).symm
      · rw [hl,sub_zero] at la lb lc
        have ha := (mul_eq_zero.mp la).resolve_right nsum
        have hb := (mul_eq_zero.mp lb).resolve_right hu
        have hc := (mul_eq_zero.mp lc).resolve_right hv
        unfold U V
        rw [ha,hb,hc]
    rw [← eq,← two_mul] at hf
    have he := (mul_eq_zero.mp hf).resolve_left twice_ne_zero
    have h₁ : U=0 := by simpa using he
    have h₂ : V=0 := eq.symm.trans h₁
    have hb := (sub_eq_zero.mp h₁).symm
    have hc := (sub_eq_zero.mp h₂).symm
    exact ⟨hb,hc,by linear_combination hg + hb + hc⟩
  · rintro ⟨hb,hc,_⟩
    exact ⟨0,by simp [hb,hc]⟩

theorem infinity_normalize {a b c d : k} (h : b^2=a^2 ∧ c^2=a^2 ∧ d^2=a^2)
    (hne : a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0) : a ≠ 0 := by
  intro ha
  simp [ha] at h
  simp [ha,h.1,h.2.1,h.2.2] at hne

noncomputable def infinityEquiv [CharZero k] :
    (Bool × Bool × Bool) ≃
    {w : k × k × k // eliminated 1 w.1 w.2.1 w.2.2 0 ∧ propRows 1 w.1 w.2.1 w.2.2} := by
  let S := {w : k × k × k // eliminated 1 w.1 w.2.1 w.2.2 0 ∧ propRows 1 w.1 w.2.1 w.2.2}
  let f : Bool × Bool × Bool → S := fun ⟨u,v,w⟩ =>
    ⟨(signed 1 u,signed 1 v,signed 1 w),by
      have h : eliminated (1:k) (signed 1 u) (signed 1 v) (signed 1 w) 0 := by
        norm_num [eliminated,normCoord,signed_sq]
      exact ⟨h,(canonical_infinity h).mpr ⟨signed_sq _ _,signed_sq _ _,signed_sq _ _⟩⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨a,b,c⟩ ⟨d,e,g⟩ he
    have inj := signed_inj (one_ne_zero : (1:k) ≠ 0)
    have h₁ : a=d := inj (congrArg (fun z : S => z.val.1) he)
    have h₂ : b=e := inj (congrArg (fun z : S => z.val.2.1) he)
    have h₃ : c=g := inj (congrArg (fun z : S => z.val.2.2) he)
    rw [h₁,h₂,h₃]
  · rintro ⟨⟨a,b,c⟩,h,hr⟩
    obtain ⟨ha,hb,hc⟩ := (canonical_infinity h).mp hr
    obtain ⟨u,hu⟩ := signed_surj ha
    obtain ⟨v,hv⟩ := signed_surj hb
    obtain ⟨w,hw⟩ := signed_surj hc
    exact ⟨(u,v,w),Subtype.ext (Prod.ext hu (Prod.ext hv hw))⟩

theorem sign_triples : Fintype.card (Bool × Bool × Bool) = 8 := by decide

end D19
