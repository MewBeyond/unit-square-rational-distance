import D19.SurfaceRefined
import D19.JetCollection

/-! Combine a separate arithmetic cover with the common geometric cut.
Only actual curve components consume degree. -/
namespace D19.Affine
open Finset
variable {B m d : ℕ} {A : ListInput B}

/-- The cover is reduced by removing duplicate curves. Pad with the
empty set. Charge zero for singletons and for curves with no rational
points. Redistribute each infinite orbit's total degree 16u over
its four selected members, giving each 4u. -/
structure Costs (U : Orbits A m) (d : ℕ) where
  cost : Fin B → ℕ
  budget : ∑ i, cost i ≤ 16*d
  projection : Fin m → ℕ
  floor : ∀ i, 4 ≤ projection i
  orbit : ∀ j, cost (U.index j) = 4*projection j.1
  finite : ∀ i, (A.piece i).Finite →
    (A.piece i).ncard ≤ 1 ∨ 8 ≤ cost i ∧ Account (cost i) (A.piece i)

theorem union_squares {ι α : Type*} (I : Finset ι) (U : ι → Set α) (c : ι → ℕ)
    (h : ∀ i, (U i).ncard ≤ 1+(c i)^2) :
    (⋃ i ∈ I, U i).ncard ≤ I.card+(∑ i ∈ I, c i)^2 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have e : (⋃ j ∈ insert i I, U j)=U i ∪ (⋃ j ∈ I, U j) := by
      ext x
      simp
    rw [e,card_insert_of_notMem hi,sum_insert hi]
    apply (Set.ncard_union_le _ _).trans
    apply (Nat.add_le_add (h i) ih).trans
    nlinarith [Nat.zero_le ((c i)*(∑ j ∈ I, c j))]

theorem weighted (U : Orbits A m) (C : Costs U d) :
    4*m ≤ d ∧
    (outside A).ncard ≤ (B-4*m)/16+16*(d-4*m)^2 := by
  classical
  let J := Finset.univ.image U.index
  let I := Finset.univ \ J
  have cardJ : J.card = 4*m := by
    unfold J
    rw [card_image_of_injective _ U.distinct]
    simp [Nat.mul_comm]
  have cardI : I.card=B-4*m := by
    unfold I
    rw [card_sdiff_of_subset (subset_univ _),cardJ,card_univ,Fintype.card_fin]
  have high : 64*m ≤ ∑ i ∈ J, C.cost i := by
    have h : ∑ _i ∈ J, 16 ≤ ∑ i ∈ J, C.cost i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      rw [C.orbit]
      have := C.floor j.1
      omega
    simpa [sum_const,cardJ,Nat.mul_comm,Nat.mul_assoc] using h
  have total : (∑ i ∈ I, C.cost i)+(∑ i ∈ J, C.cost i) ≤ 16*d := by
    unfold I
    rw [sum_sdiff (subset_univ _)]
    exact C.budget
  have left : (∑ i ∈ I, C.cost i) ≤ 16*(d-4*m) := by omega
  have one (i) : (residual A i).ncard ≤ 1+(C.cost i)^2 := by
    by_cases h : (A.piece i).Finite
    · simp only [residual,h,and_true,Set.setOf_mem_eq]
      rcases C.finite i h with hl | ⟨hc,ac⟩
      · omega
      · have := (account_bound hc ac).2
        omega
    · simp [residual,h]
  let R := ⋃ i ∈ I, residual A i
  have fr : R.Finite := by
    apply (Set.finite_iUnion fun i => (residual_bound A i).1).subset
    intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact Set.mem_iUnion.mpr ⟨i,(Set.mem_iUnion.mp hi).choose_spec⟩
  have range : Set.MapsTo lift (outside A ×ˢ Set.univ) R := by
    rintro ⟨p,b⟩ ⟨hp,_⟩
    obtain ⟨i,hi⟩ := A.cover (lift (p,b))
    have fi : (A.piece i).Finite := by
      by_contra hn
      exact hp i hn ⟨_,hi,forget_lift _⟩
    have ni : i∉J := by
      intro he
      obtain ⟨j,_,e⟩ := mem_image.mp he
      exact U.infinite j (e.symm ▸ fi)
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,ni⟩,hi,fi⟩⟩
  have bound := (Set.ncard_le_ncard_of_injOn lift range injective.injOn fr).trans
    ((union_squares I (residual A) C.cost one).trans
      (Nat.add_le_add_left (Nat.pow_le_pow_left left 2) I.card))
  rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,
    show Fintype.card Bits=16 by decide,cardI,mul_pow] at bound
  omega

theorem orbit_degrees (u e a k : ℕ) (rank : e≤4)
    (canonical : k=e*u) (degree : a≤2*u) :
    k ≤ 4*u ∧ a ≤ 2*u := by
  exact ⟨canonical ▸ Nat.mul_le_mul_right u rank, degree⟩

end D19.Affine
