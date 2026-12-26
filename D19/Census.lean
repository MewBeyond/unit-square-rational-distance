import D19.OcticAlgebra
import D19.Lattice
import D19.Biquadratic

/-! Counting disjoint geometric families. A chart gives the incidence of the
labels with actual curves and the reduction of each affine image. We compute
cardinalities from the branch and orbit enumeration, then rule out points
on the whole union. -/
namespace D19.Census
open Affine

def conicCount :=
  (Conics.survivors.map (fun w => w.2 * (if w.1.1 == [0,1] then 2 else 1))).sum

/-- Nodes, two-branch graphs and the orbit over the sextic. -/
abbrev R := Fin Picard.nodes.length ⊕ Fin (Graphs.number 2 2) × Fin (16/2) ⊕ Bits
/-- Marked rulings and four-branch graphs with stabilizer of order four. -/
abbrev E := (Fin 5 × Bool) ⊕ Fin (Graphs.number 4 4) × Fin (16/4)
/-- The remaining graphs, ordinary conics and the extra plane quartics. -/
abbrev T := (Fin (Graphs.number 4 8) × Fin (16/8)) ⊕
  (Fin conicCount × Fin (16/4)) ⊕ (Fin Biquadratic.newCount × Fin (16/4))

theorem labels :
    Nat.card R=80 ∧ Nat.card E=50 ∧ Nat.card T=88 ∧ Nat.card (E ⊕ T)=138 := by
  have c : conicCount=10 := by unfold conicCount; rw [Conics.dual_survivors]; rfl
  have q : Nat.card Bits=16 := by rw [Nat.card_eq_fintype_card]; decide
  have a : Nat.card R=80 := by
    unfold R
    rw [Nat.card_sum,Nat.card_fin,Picard.parity.1,Nat.card_sum,Nat.card_prod,
      Nat.card_fin,Nat.card_fin,Graphs.profile_count.1,q]
  have b : Nat.card E=50 := by
    unfold E
    rw [Nat.card_sum,Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin,Nat.card_fin,
      Graphs.profile_count.2.1,Nat.card_eq_fintype_card]
    decide
  have t : Nat.card T=88 := by
    unfold T
    simp only [Nat.card_sum,Nat.card_prod,Nat.card_fin,Graphs.profile_count.2.2,c,
      Biquadratic.totals.1]
  exact ⟨a,b,t,by rw [Nat.card_sum,b,t]⟩

inductive ImageTest (p : PlanePoint) : Prop
  | orbit (z : Point ℚ) (mem : z.onX) (chart : z.t=1)
      (same : (z.x,z.y)=p.val) (orbit : z.known)
  | zero (h : ∃ w : Tuple, attached p.val w ∧
      (w.1=0 ∨ w.2.1=0 ∨ w.2.2.1=0 ∨ w.2.2.2=0))
  | sextic (eq : Sextic.equation p.val.1 p.val.2=0)

theorem no_test {p : PlanePoint} (test : ImageTest p) : False := by
  cases test with
  | orbit _ h a _ t => exact Point.excludes t h a
  | zero h =>
    obtain ⟨w,v,z⟩ := h
    obtain ⟨a,b,c,d⟩ := nonzero v
    exact z.elim a (fun t => t.elim b (fun u => u.elim c d))
  | sextic e => exact Sextic.no_rational (chosen p) e

/-- The two scope conditions are defined separately since the last row
of the table is not an exhaustive calculation in degree eight. -/
structure Data (C : Type*) where
  κ : C → ℕ
  genus : C → ℕ
  plane : C → ℕ
  u : C → ℕ
  v : C → ℕ
  points : C → Set SignedPoint

variable {C : Type*} (X : Data C)

def early (g : ℕ) := {c | X.genus c=g ∧ X.κ c ≤ 6}
def listed (g : ℕ) :=
  {c | X.genus c=g ∧ (X.κ c ≤ 6 ∨ X.plane c ≤ 2 ∨ (X.u c≤2 ∧ X.v c≤2))}

/-- The algebro-geometric identifications described in the text. -/
structure Charts where
  r : R → C
  e : E → C
  t : T → C
  ri : Function.Injective r
  ei : Function.Injective e
  ti : Function.Injective t
  rrange : Set.range r=early X 0
  erange : Set.range e=early X 1
  trange : Set.range t=listed X 1 \ early X 1
  rational : listed X 0 ⊆ early X 0
  testR : ∀ i, ∀ s ∈ X.points (r i), ImageTest (forget s)
  testE : ∀ i, ∀ s ∈ X.points (e i), ImageTest (forget s)
  testT : ∀ i, ∀ s ∈ X.points (t i), ImageTest (forget s)

variable {X} (A : Charts X)

theorem label_ranges (A : Charts X) :
    listed X 0 = Set.range A.r ∧
      listed X 1 = Set.range A.e ∪ Set.range A.t := by
  rw [A.rrange,A.erange,A.trange]
  constructor
  · exact Set.Subset.antisymm A.rational (fun c h => ⟨h.1,.inl h.2⟩)
  · ext c
    constructor
    · intro h
      by_cases v : c ∈ early X 1
      · exact .inl v
      · exact .inr ⟨h,v⟩
    · rintro (h|h)
      · exact ⟨h.1,.inl h.2⟩
      · exact h.1

theorem empty (A : Charts X) (c : C) (h : c ∈ listed X 0 ∪ listed X 1) :
    X.points c=∅ := by
  rw [(label_ranges A).1,(label_ranges A).2] at h
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  rcases h with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact no_test (A.testR i p hp)
  · exact no_test (A.testE i p hp)
  · exact no_test (A.testT i p hp)

theorem totals (A : Charts X) :
    (early X 0).ncard=80 ∧ (early X 1).ncard=50 ∧
    (listed X 0).ncard=80 ∧ (listed X 1).ncard=138 ∧
    ∀ c ∈ listed X 0 ∪ listed X 1, X.points c=∅ := by
  have a := (Set.ncard_range_of_injective A.ri).trans labels.1
  have b := (Set.ncard_range_of_injective A.ei).trans labels.2.1
  have d := (Set.ncard_range_of_injective A.ti).trans labels.2.2.1
  have dis : Disjoint (Set.range A.e) (Set.range A.t) := by
    rw [A.erange,A.trange]
    exact Set.disjoint_left.mpr fun _ h t => t.2 h
  refine ⟨A.rrange ▸ a,A.erange ▸ b,(label_ranges A).1.symm ▸ a,?_,empty A⟩
  rw [(label_ranges A).2,Set.ncard_union_eq dis (Set.finite_range _) (Set.finite_range _),b,d]

end D19.Census
