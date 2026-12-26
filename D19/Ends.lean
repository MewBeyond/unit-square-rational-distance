import D19.Cusps
import D19.ThroughEight

/-! The rational curves with at most two points missing on the smooth
completion. We use the same geometric charts as the projective census. -/

namespace D19.Ends
open Census

/-- Quantities on the signed line, before taking the grid quotient. -/
structure Visits (m : ℕ) where
  a : ℕ
  b : ℕ
  sa : ℕ
  sb : ℕ
  count : ℕ
  poles₁ : sa ≤ m
  poles₂ : sb ≤ m
  rh₁ : 2*a+4 ≤ count+2*sa
  rh₂ : 2*b+4 ≤ count+2*sb
  circle : count ≤ a+b

theorem equality {m : ℕ} (V : Visits m) (hm : m ≤ 2) :
    V.a=V.b ∧ V.count=2*V.a ∧ V.sa=2 ∧ V.sb=2 := by
  have := V.poles₁
  have := V.poles₂
  have := V.rh₁
  have := V.rh₂
  have := V.circle
  omega

/-- Up to simultaneous sign reversal four leading sign pairs have at
most two types. -/
theorem leading (a b : Fin 4 → Bool) :
    ∃ i j, i≠j ∧ (a i == a j)=(b i == b j) := by
  by_contra! h
  have inj : Function.Injective (fun i => (a i == b i)) := by
    intro i j e
    by_contra neq
    apply h i j neq
    dsimp only at e
    have q : ∀ r s t u : Bool, (r == t)=(s == u) → (r == s)=(t == u) := by decide
    exact q _ _ _ _ e
  have := Fintype.card_le_of_injective _ inj
  simp at this

/-- At the chosen pole the inertia is trivial for even total order.
Total ramification identifies its size with the whole cover degree. -/
structure Distinct (κ : ℕ) where
  n : ℕ
  e : ℕ
  data : Cusps.Data n
  inertia : 2 ∣ data.a+data.b → e=1
  degree : κ=e*n

theorem quartic {κ : ℕ} (D : Distinct κ) : κ=4 := by
  obtain ⟨a,b,n⟩ := Cusps.orders D.data
  have h := D.inertia (by rw [a,b]; decide)
  rw [D.degree,h,n]

abbrev Label := (Fin (Graphs.number 2 2) × Fin (16/2)) ⊕ Affine.Bits

theorem labels : Nat.card Label=40 := by
  have a := Census.labels.1
  change Nat.card (Fin Picard.nodes.length ⊕ Label)=80 at a
  rw [Nat.card_sum,Nat.card_fin,Picard.parity.1] at a
  omega

variable {C : Type*} {X : Data C}

def short (X : Data C) (ends : C → ℕ) :=
  {c | 0 < X.κ c ∧ X.genus c=0 ∧ ends c≤2}

def names (A : Charts X) (i : Label) := A.r (.inr i)

/-- The ordinary equal-order case reduces to plane degree at most two.
The analytic expansion and common universal cover supply the other
case, with explicit pole and permutation data. -/
structure Incidence (A : Charts X) (ends : C → ℕ) where
  node : ∀ i, X.κ (A.r (.inl i))=0
  affine : ∀ i, 0 < X.κ (names A i) ∧ ends (names A i)=2
  images : ∀ c ∈ short X ends, X.plane c ≤ 2 ∨
    ∃ V : Visits (ends c), V.a=V.b → V.count=2*V.a → V.sa=2 → V.sb=2 →
      X.plane c ≤ 2 ∨ Nonempty (Distinct (X.κ c))

theorem complete {A : Charts X} {ends : C → ℕ} (I : Incidence A ends) :
    short X ends = Set.range (names A) := by
  ext c
  constructor
  · intro h
    have inc : c ∈ listed X 0 := by
      refine ⟨h.2.1,?_⟩
      rcases I.images c h with small|⟨V,e⟩
      · exact .inr (.inl small)
      obtain ⟨a,n,p,q⟩ := equality V h.2.2
      rcases e a n p q with small|hD
      · exact .inr (.inl small)
      · obtain ⟨D⟩ := hD
        exact .inl (by rw [quartic D]; decide)
    rw [(label_ranges A).1] at inc
    obtain ⟨i,rfl⟩ := inc
    cases i with
    | inl i => exact ((Nat.ne_of_gt h.1) (I.node i)).elim
    | inr i => exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    have h : names A i ∈ early X 0 := by
      rw [← A.rrange]
      exact ⟨.inr i,rfl⟩
    exact ⟨(I.affine i).1,h.1,(I.affine i).2.le⟩

theorem census {A : Charts X} {ends : C → ℕ} (I : Incidence A ends) :
    (short X ends).ncard=40 ∧ ∀ c ∈ short X ends, ends c=2 ∧ X.points c=∅ := by
  have inj : Function.Injective (names A) := A.ri.comp Sum.inr_injective
  rw [complete I,Set.ncard_range_of_injective inj,labels]
  refine ⟨rfl,?_⟩
  rintro _ ⟨i,rfl⟩
  refine ⟨(I.affine i).2,empty A _ (Or.inl ?_)⟩
  rw [(label_ranges A).1]
  exact ⟨.inr i,rfl⟩

end D19.Ends
