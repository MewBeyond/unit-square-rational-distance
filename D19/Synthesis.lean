import D19.RationalConics

/-! Connecting the independent calculations to the named geometric inputs. -/
namespace D19
open Rational
namespace Point

/-- Representatives of the affine obstructions, in the chart t=1.
For the extra edge conic the coefficient of the irrational parameter
and the constant part must vanish separately. -/
def excludedBase (p : Point ℚ) : Prop :=
  p.x=p.y ∨ p.y=0 ∨ p.y=1/2 ∨ p.x^2+p.y^2=p.x+p.y ∨ p.x^2+p.y^2=1 ∨
  member 4 (-4) (p.y^2-1) (p.x^2-p.x+p.y^2-1) ∨
  member 0 1 (p.x^2-p.x+p.y^2-2*p.y) p.y ∨
  (p.x+p.y-1)^2+2*(p.x-p.y)^2=2 ∨ extra_quartic p.x p.y

inductive known : Point ℚ → Prop
  | base {p} : excludedBase p → known p
  | rotate {p} : known p.R → known p
  | reflect {p} : known p.S → known p

theorem excludes
    {p : Point ℚ} (e : known p) (pt : p.onX) (ht : p.t=1) : False := by
  induction e with
  | rotate _ ih => exact ih (rot pt) ht
  | reflect _ ih => exact ih (refl pt) ht
  | @base p h =>
    unfold onX at pt
    rw [ht] at pt
    rcases h with h|h|h|h|h|h|h|h|h
    · rw [h] at pt
      exact diagonal pt.1 pt.2.2.2
    · rw [h] at pt
      exact no_edge pt
    · rw [h] at pt
      exact no_midline pt
    · exact circumcircle pt h
    · exact corner_circle pt.2.1 pt.2.2.1 h
    · rcases edge_conic h with hx|hx
      · rw [hx] at pt
        exact no_gap (Or.inl rfl) (t:=p.y) (w:=p.b) (z:=p.d)
          (by linarith [pt.2.1]) (by norm_num; linarith [pt.2.2.2])
      · rw [hx] at pt
        exact no_gap (Or.inl rfl) (t:=p.y) (w:=p.a) (z:=p.c)
          (by linarith [pt.1]) (by norm_num; linarith [pt.2.2.1])
    · rw [imaginary_circle h] at pt
      exact no_edge pt
    · exact no_ellipse pt h
    · exact no_extra_quartic pt h

end Point

/-- Intersection and bigness facts for the same resolution.
Small r uses the jet proposition; larger r uses the two symmetric criteria. -/
structure Bridge {C : Type*} (X : Surface C) (r : ℕ) (s : Resolution r) where
  nefBig : 0<s.k → (∀ c, 0 ≤ s.canonical c) → X.bigCanonical
  symmetric : 6 ≤ r → X.SymmetricInput r
  jet : r<6 → X.JetInput

theorem minimal_AQH {C : Type*} {X : Surface C} {r : ℕ} (hr : 4≤r)
    (s : Resolution r) (B : Bridge X r s) :
    X.bigCanonical ∧ X.AQH ∧ (¬ ∃ c, s.rationalSmooth c ∧ s.self c= -1) ∧
    s.k=K2 r ∧ s.e=euler r ∧ s.hol=chi r ∧ s.pg=genusP r ∧ s.q=0 := by
  obtain ⟨pos,nef,no⟩ := nef_minimal hr s
  have gt := B.nefBig pos nef
  refine ⟨gt,?_,no,resolve hr s⟩
  by_cases high : 9≤r
  · exact X.via_bog high gt (B.symmetric (by omega))
  by_cases mid : 6≤r
  · exact X.via_btv mid gt (B.symmetric mid)
  exact X.via_jets gt (B.jet (by omega))

theorem bounded_count {g f d D smooth singular actual : ℕ} (bound : ℕ → ℕ → ℕ)
    (input : smooth ≤ bound g f)
    (genus : g ≤ D) (field : f ≤ d)
    (defect : singular ≤ D-g) (compare : actual ≤ smooth+singular) :
    actual ≤ (Finset.range (D+1)).sup (fun i =>
      (Finset.range (d+1)).sup (bound i)) + D := by
  have a : bound g f ≤ (Finset.range (d+1)).sup (bound g) :=
    Finset.le_sup (f:=bound g) (Finset.mem_range.mpr (by omega))
  have b : (Finset.range (d+1)).sup (bound g) ≤
      (Finset.range (D+1)).sup (fun i => (Finset.range (d+1)).sup (bound i)) :=
    Finset.le_sup (f:=fun i => (Finset.range (d+1)).sup (bound i))
      (Finset.mem_range.mpr (show g<D+1 by omega))
  omega

/-- If a separate surface estimate is supplied, its complement reduces to
a finite union. There is no inference of this estimate from Theorem C. -/
theorem separate_surface {P I : Type*} {S : Set P} {h : P → ℝ}
    (finiteHeight : Heights.Northcott h) (exceptional : Set I) (he : exceptional.Finite)
    (curves : I → Set P) (low : Set I) (high : ∀ i ∈ exceptional, i ∉ low → (curves i).Finite)
    (M : ℝ) (reduction : ∀ p ∈ S, h p ≤ M ∨ ∃ i ∈ exceptional, p ∈ curves i) :
    (S \ ⋃ i ∈ low, curves i).Finite := by
  have hdiff : (exceptional \ low).Finite := he.diff
  apply ((finiteHeight M).union (hdiff.biUnion (t:=curves)
    (fun i hi => high i hi.1 hi.2))).subset
  rintro p ⟨hp,hout⟩
  rcases reduction p hp with hm | ⟨i,hi,hc⟩
  · exact Or.inl hm
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,⟨hi,fun hil =>
      hout (Set.mem_iUnion₂.mpr ⟨i,hil,hc⟩)⟩,hc⟩)

end D19
