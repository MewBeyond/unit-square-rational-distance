import D19.Synthesis
import Mathlib.Data.Set.Card

/-! The signed rational affine problem has exactly sixteen points over every
plane solution. Both sets may be empty. -/
namespace D19.Affine

abbrev Tuple := ℚ × ℚ × ℚ × ℚ
abbrev Bits := Bool × Bool × Bool × Bool

def attached (p : ℚ × ℚ) (t : Tuple) : Prop :=
  raw p.1 p.2 t.1 t.2.1 t.2.2.1 t.2.2.2 1

abbrev PlanePoint := {p : ℚ × ℚ // ∃ t : Tuple, attached p t}
abbrev SignedPoint := {t : Tuple // eliminated t.1 t.2.1 t.2.2.1 t.2.2.2 1}

theorem nonzero {x y a b c d : ℚ} (h : raw x y a b c d 1) :
    a≠0 ∧ b≠0 ∧ c≠0 ∧ d≠0 := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro e; rw [e] at ha
    have f : x=0 := by nlinarith [sq_nonneg y]
    have g : y=0 := by nlinarith [sq_nonneg x]
    apply Rational.no_sqrt_two d
    rw [hd,f,g]; norm_num
  · intro e; rw [e] at hb
    have f : x=1 := by nlinarith [sq_nonneg y]
    have g : y=0 := by nlinarith [sq_nonneg (x-1)]
    apply Rational.no_sqrt_two c
    rw [hc,f,g]; norm_num
  · intro e; rw [e] at hc
    have f : x=0 := by nlinarith [sq_nonneg (y-1)]
    have g : y=1 := by nlinarith [sq_nonneg x]
    apply Rational.no_sqrt_two b
    rw [hb,f,g]; norm_num
  · intro e; rw [e] at hd
    have f : x=1 := by nlinarith [sq_nonneg (y-1)]
    have g : y=1 := by nlinarith [sq_nonneg (x-1)]
    apply Rational.no_sqrt_two a
    rw [ha,f,g]; norm_num

def coordinates (t : Tuple) : ℚ × ℚ :=
  (normCoord t.1 t.2.1 1/(2*1),normCoord t.1 t.2.2.1 1/(2*1))

theorem unique {p : ℚ × ℚ} {t : Tuple} (h : attached p t) : coordinates t=p := by
  obtain ⟨hx,hy,_⟩ := distance_differences h
  unfold coordinates
  rw [← hx,← hy,mul_div_cancel_left₀ _ (by norm_num),mul_div_cancel_left₀ _ (by norm_num)]

def forget (s : SignedPoint) : PlanePoint :=
  ⟨coordinates s.val,s.val,inverse_map one_ne_zero s.property⟩

noncomputable def choose (p : PlanePoint) : Tuple := Classical.choose p.property
theorem chosen (p : PlanePoint) : attached p.val (choose p) := Classical.choose_spec p.property

def changeSigns (t : Tuple) (s : Bits) : Tuple :=
  (signed t.1 s.1,signed t.2.1 s.2.1,signed t.2.2.1 s.2.2.1,signed t.2.2.2 s.2.2.2)

theorem preserve {p : ℚ × ℚ} {t : Tuple} (h : attached p t) (s : Bits) :
    attached p (changeSigns t s) := by
  simpa only [attached,raw,changeSigns,signed_sq] using h

noncomputable def lift (z : PlanePoint × Bits) : SignedPoint :=
  ⟨changeSigns (choose z.1) z.2,raw_to_eliminated (preserve (chosen z.1) z.2)⟩

theorem forget_lift (z : PlanePoint × Bits) : forget (lift z)=z.1 :=
  Subtype.ext (unique (preserve (chosen z.1) z.2))

theorem injective : Function.Injective lift := by
  rintro ⟨p,a,b,c,d⟩ ⟨q,i,j,k,l⟩ e
  have first := congrArg forget e
  rw [forget_lift,forget_lift] at first
  change p=q at first
  subst q
  obtain ⟨ha,hb,hc,hd⟩ := nonzero (chosen p)
  have he := congrArg Subtype.val e
  simp only [lift,changeSigns,Prod.mk.injEq] at he
  rw [signed_inj ha he.1,signed_inj hb he.2.1,signed_inj hc he.2.2.1,signed_inj hd he.2.2.2]

theorem surjective : Function.Surjective lift := by
  intro s
  let p := forget s
  obtain ⟨a,b,c,d⟩ := chosen p
  obtain ⟨i,j,k,l⟩ : attached p.val s.val := inverse_map one_ne_zero s.property
  obtain ⟨u,hu⟩ := signed_surj (i.trans a.symm)
  obtain ⟨v,hv⟩ := signed_surj (j.trans b.symm)
  obtain ⟨w,hw⟩ := signed_surj (k.trans c.symm)
  obtain ⟨z,hz⟩ := signed_surj (l.trans d.symm)
  refine ⟨(p,u,v,w,z),Subtype.ext ?_⟩
  simp only [lift,changeSigns,hu,hv,hw,hz]

noncomputable def equivalence : PlanePoint × Bits ≃ SignedPoint :=
  Equiv.ofBijective lift ⟨injective,surjective⟩

theorem lift_count (p : PlanePoint) : {s | forget s=p}.ncard=16 := by
  have e : {s | forget s=p}= (fun b : Bits => lift (p,b)) '' Set.univ := by
    ext s
    constructor
    · intro h
      obtain ⟨⟨q,b⟩,rfl⟩ := surjective s
      change forget _=p at h
      rw [forget_lift] at h
      exact ⟨b,Set.mem_univ _,by change q=p at h; subst q; rfl⟩
    · rintro ⟨b,_,rfl⟩; exact forget_lift _
  rw [e,Set.ncard_image_of_injective _ (fun i j h => (Prod.mk.inj (injective h)).2),
    Set.ncard_univ,Nat.card_eq_fintype_card]
  decide

end D19.Affine
