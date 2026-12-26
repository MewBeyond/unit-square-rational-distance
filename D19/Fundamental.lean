import D19.PlaneCubic
import Mathlib.GroupTheory.Abelianization.Defs

/-! Normal generation in the product description. Both orbifold groups
are identified with the same presentation, with matching generator labels. -/
namespace D19.Fundamental
variable {G : Type*} [Group G]

/-- All pairs having equal abelianizations lie in any subgroup that contains
each pair of generators with an arbitrary conjugate in the first factor. -/
theorem paired (S : Set G) (gen : Subgroup.closure S=⊤) (N : Subgroup (G × G))
    (fix : ∀ g, ∀ x ∈ S, (g*x*g⁻¹,x) ∈ N) {a b : G}
    (eq : Abelianization.of a=Abelianization.of b) : (a,b) ∈ N := by
  have every (g x : G) : (g*x*g⁻¹,x) ∈ N := by
    let f : G →* G × G := (MulAut.conj g).toMonoidHom.prod (MonoidHom.id G)
    have all : Subgroup.closure S ≤ N.comap f := by
      rw [Subgroup.closure_le]
      exact fun y hy => fix g y hy
    exact all (show x ∈ Subgroup.closure S from gen.symm ▸ Subgroup.mem_top x)
  have diag (x : G) : (x,x) ∈ N := by simpa using every 1 x
  let L := N.comap (MonoidHom.inl G G)
  have comm : commutator G ≤ L := by
    apply Subgroup.commutator_le.mpr
    intro g _ x _
    change (g*x*g⁻¹*x⁻¹, (1:G)) ∈ N
    have h := N.mul_mem (every g x) (N.inv_mem (diag x))
    simpa using h
  have inKer : a*b⁻¹ ∈ (Abelianization.of : G →* Abelianization G).ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,eq,mul_inv_cancel]
  rw [Abelianization.ker_of] at inKer
  have ha : (a*b⁻¹,(1:G)) ∈ N := comm inKer
  simpa [mul_assoc] using N.mul_mem ha (diag b)

end D19.Fundamental
