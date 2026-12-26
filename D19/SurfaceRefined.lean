import D19.SmallPlane

/-! A surface calculation conditional on the listed cover. Each of the m
infinite images accounts for at least four distinct indices. -/
namespace D19.Affine

variable {B m : ℕ} (A : ListInput B)

/-- The four choices come from sign translates of the chosen component.
The geometric orbit calculation supplies the map to the cover. -/
structure Orbits (m : ℕ) where
  index : Fin m × Fin 4 → Fin B
  distinct : Function.Injective index
  infinite : ∀ j, (A.piece (index j)).Infinite

theorem refined (U : Orbits A m) :
    m≤B/4 ∧ (outside A).Finite ∧ (outside A).ncard ≤ 4*B^2*(B-4*m) := by
  classical
  let J := Finset.univ.image U.index
  let I : Finset (Fin B) := Finset.univ \ J
  have sizeJ : J.card = 4*m := by
    rw [show J=Finset.univ.image U.index from rfl,
      Finset.card_image_of_injective _ U.distinct]
    simp [Nat.mul_comm]
  have enough := Finset.card_le_univ J
  rw [sizeJ,Fintype.card_fin] at enough
  have sizeI : I.card=B-4*m := by
    rw [show I=Finset.univ \ J from rfl,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      sizeJ,Finset.card_univ,Fintype.card_fin]
  let R := ⋃ i ∈ I, residual A i
  have fr : R.Finite := by
    apply (Set.finite_iUnion fun i => (residual_bound A i).1).subset
    intro p hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact Set.mem_iUnion.mpr ⟨i,(Set.mem_iUnion.mp hi).choose_spec⟩
  have cr : R.ncard ≤ (B-4*m)*(8*B)^2 := by
    rw [← sizeI]
    exact finite_union_bound I (residual A) _ (fun i => (residual_bound A i).2)
  have range : Set.MapsTo lift (outside A ×ˢ Set.univ) R := by
    rintro ⟨p,b⟩ ⟨hp,_⟩
    obtain ⟨i,hi⟩ := A.cover (lift (p,b))
    have fi : (A.piece i).Finite := by
      by_contra hn
      exact hp i hn ⟨_,hi,forget_lift _⟩
    have ni : i∉J := by
      intro he
      obtain ⟨j,_,e⟩ := Finset.mem_image.mp he
      exact U.infinite j (e.symm ▸ fi)
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ni⟩,hi,fi⟩⟩
  have bound := (Set.ncard_le_ncard_of_injOn lift range injective.injOn fr).trans cr
  rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,
    show Fintype.card Bits=16 by decide] at bound
  exact ⟨by omega,(sparse A).1,by nlinarith⟩

end D19.Affine
