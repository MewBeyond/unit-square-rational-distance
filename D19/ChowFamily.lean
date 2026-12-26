import D19.SurfaceRefined

/-! Composing the empty-marking inequality with a finite atlas. The index
may itself include the field, the variable centres, and a selected component.
Each input constant precedes the index. -/
namespace D19.Heights

variable {P G T : Type*} {point : Presentation → G → Prop} {H : G → ℝ}
  {h : P → ℝ} {base δ : T → ℝ} {family : T → Set P}

/-- Normalization graphs, or a finite-projection estimate at the remaining
points. The latter includes a singular point without a rational branch.
Use base = Chow height, or the height of the family parameter. -/
structure Atlas (point : Presentation → G → Prop) (H : G → ℝ)
    (h : P → ℝ) (base δ : T → ℝ) (family : T → Set P) where
  bounds : Bounds
  L : ℝ
  S : ℝ
  nonneg : 0 ≤ S
  par : ∀ i, 0 ≤ base i
  discr : ∀ i, 0 ≤ δ i
  charts : ∀ i, ∀ p ∈ family i,
    (∃ c q, suitable c bounds ∧ 2≤c.genus ∧ point c q ∧
      h p ≤ H q ∧ cost c ≤ L*(1+base i+δ i)) ∨ h p ≤ S*(1+base i+δ i)

def Conclusion (h : P → ℝ) (base δ : T → ℝ) (family : T → Set P) : Prop :=
  ∃ L : ℝ, 0≤L ∧
    (∀ i, ∀ p ∈ family i, h p ≤ L*(1+base i+δ i)) ∧
    (∀ i, (family i).Finite) ∧
    ∀ M : ℝ, {p | ∃ i, base i+δ i≤M ∧ p ∈ family i}.Finite

theorem chow_family (tc : TheoremC point H) (hn : ∀ q, 0≤H q) (north : Northcott h)
    (A : Atlas point H h base δ family) :
    Conclusion h base δ family := by
  obtain ⟨a,ha,u⟩ := uniform tc hn A.bounds
  let L := max ((A.bounds.degree:ℝ)*a*A.L) A.S
  have hL : 0≤L := A.nonneg.trans (le_max_right _ _)
  have bound (i : T) (p : P) (hp : p ∈ family i) : h p ≤ L*(1+base i+δ i) := by
    have hp0 : 0≤1+base i+δ i := by linarith [A.par i,A.discr i]
    apply normalization_transfer (Nat.cast_nonneg A.bounds.degree) ha hp0
    rcases A.charts i p hp with ⟨c,q,hc,hg,hq,hl,hb⟩|hs
    · exact Or.inl ⟨H q,cost c,hl,u c hc hg q hq,hb⟩
    · exact Or.inr hs
  refine ⟨L,hL,bound,fun i => fibre_finite north _ _ (bound i),?_⟩
  apply bounded_family north (fun i => base i+δ i) family hL
  exact fun i p hp => by simpa only [add_assoc] using bound i p hp

end D19.Heights
