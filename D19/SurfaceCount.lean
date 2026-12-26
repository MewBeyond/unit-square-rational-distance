import D19.Signs

/-! Quantitative supplement with a separate surface-cover hypothesis.
No curve-height estimate produces the cover. -/
namespace D19.Affine

/-- The finite pieces in a Lang cover. The input for an intersection with
a conjugate is Bézout. For descended curves use the genus defect and Mazur. -/
inductive Account (E : ℕ) (C : Set SignedPoint) : Prop
  | singleton (f : C.Finite) (c : C.ncard≤1)
  | conjugate (f : C.Finite) (bezout : C.ncard ≤ E^2)
  | descended (T U : Set SignedPoint) (ft : T.Finite) (fu : U.Finite)
    (sub : C ⊆ T ∪ U) (defect : 2*T.ncard ≤ (E-1)*(E-2)) (torsion : U.ncard≤16)

theorem account_bound {E : ℕ} (he : 8≤E) {C : Set SignedPoint} (h : Account E C) :
    C.Finite ∧ C.ncard≤E^2 := by
  cases h with
  | singleton f c => exact ⟨f,by nlinarith⟩
  | conjugate f e => exact ⟨f,e⟩
  | descended T U ft fu sub defect torsion =>
    have small : (E-1)*(E-2)≤E^2 := by
      rw [pow_two]; exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    refine ⟨(ft.union fu).subset sub,?_⟩
    apply (Set.ncard_le_ncard sub (ft.union fu)).trans
    apply (Set.ncard_union_le T U).trans
    nlinarith

/-- Index a cover of at most B pieces by padding with empty sets.
The equations, degree estimates and geometric classification are inputs.
B = ack 23 5 and E = 8*B in the application. -/
structure ListInput (B : ℕ) where
  pos : 0<B
  piece : Fin B → Set SignedPoint
  cover : ∀ p, ∃ i, p ∈ piece i
  classification : ∀ i, (piece i).Finite → Account (8*B) (piece i)

variable {B : ℕ} (A : ListInput B)

def outside : Set PlanePoint :=
  {p | ∀ i, (A.piece i).Infinite → p ∉ forget '' A.piece i}

def residual (i : Fin B) : Set SignedPoint :=
  {p | p ∈ A.piece i ∧ (A.piece i).Finite}

theorem residual_bound (i : Fin B) : (residual A i).Finite ∧ (residual A i).ncard≤(8*B)^2 := by
  by_cases h : (A.piece i).Finite
  · have h₀ := A.pos
    simpa only [residual,h,and_true,Set.setOf_mem_eq] using
      (account_bound (E:=8*B) (by omega) (A.classification i h))
  · simp [residual,h]

theorem finite_union_bound {ι α : Type*} (I : Finset ι) (U : ι → Set α) (k : ℕ)
    (h : ∀ i, (U i).ncard≤k) : (⋃ i ∈ I, U i).ncard ≤ I.card*k := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
    have e : (⋃ j ∈ insert i I, U j)=U i ∪ (⋃ j ∈ I, U j) := by
      ext x; simp
    rw [e,add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (h i) ih)

theorem sparse : (outside A).Finite ∧ (outside A).ncard ≤ 4*B^3 := by
  let R := ⋃ i, residual A i
  have fr : R.Finite := Set.finite_iUnion (fun i => (residual_bound A i).1)
  have cr : R.ncard ≤ B*(8*B)^2 := by
    simpa [R] using finite_union_bound Finset.univ (residual A) ((8*B)^2)
      (fun i => (residual_bound A i).2)
  have range : Set.MapsTo lift (outside A ×ˢ Set.univ) R := by
    rintro ⟨p,b⟩ ⟨hp,_⟩
    obtain ⟨i,hi⟩ := A.cover (lift (p,b))
    refine Set.mem_iUnion.mpr ⟨i,hi,?_⟩
    by_contra hn
    exact hp i hn ⟨_,hi,forget_lift _⟩
  have bound := (Set.ncard_le_ncard_of_injOn lift range injective.injOn fr).trans cr
  rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,
    show Fintype.card Bits=16 by decide] at bound
  have fit : (outside A ×ˢ (Set.univ : Set Bits)).Finite :=
    Set.Finite.of_injOn range injective.injOn fr
  refine ⟨(fit.image Prod.fst).subset ?_,?_⟩
  · intro p hp
    exact ⟨(p,false,false,false,false),⟨hp,Set.mem_univ _⟩,rfl⟩
  · nlinarith

theorem finite_ceiling (A : ListInput B) (h : (Set.univ : Set PlanePoint).Finite) :
    (Set.univ : Set PlanePoint).ncard ≤ 4*B^3 := by
  letI : Finite PlanePoint := Set.finite_univ_iff.mp h
  letI : Fintype PlanePoint := Fintype.ofFinite _
  have fs := (Set.finite_univ (α:=PlanePoint × Bits)).image lift
  have all (i : Fin B) : (A.piece i).Finite := by
    apply fs.subset
    intro p _
    obtain ⟨z,rfl⟩ := surjective p
    exact ⟨z,Set.mem_univ _,rfl⟩
  have eq : outside A=Set.univ := Set.eq_univ_of_forall (fun _ i inf => (inf (all i)).elim)
  rw [← eq]
  exact (sparse A).2

end D19.Affine
