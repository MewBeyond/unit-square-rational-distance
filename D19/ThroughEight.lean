import D19.Census
import D19.SmallPlane

/-! From octic charts to finiteness for affine signed rational points.
A single terminal branch count is enough at a nonsingular parameter. -/

namespace D19.Octic

theorem reduction {x y : ℤ} (p : 2∣x) (q : 2∣y) (s : x^2+y^2≤8)
    (nx : x≤0) (ny : x=0 → y≤0) : (report x y).2.2.2=true := by
  have bx : -2≤x ∧ x≤2 := by
    have := sq_nonneg y
    constructor <;> by_contra! <;> nlinarith
  have by' : -2≤y ∧ y≤2 := by
    have := sq_nonneg x
    constructor <;> by_contra! <;> nlinarith
  have cases : (x=0 ∧ y=0) ∨ (x= -2 ∧ y=0) ∨ (x=0 ∧ y= -2) ∨
      (x= -2 ∧ y=2) ∨ (x= -2 ∧ y= -2) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [A]
  · rw [B]
  · rw [C]
  · rw [D]
  · rw [E]

/-- Odd words give the first two nets or the third net of quadrics.
Even words give the odd-visit test or a ramified map to a positive
genus curve. The geometric discriminant computations give either
the indicated ramification or one of the exceptional parameters. -/
inductive Terminal (g : ℤ) : Prop
  | root (w : NoRoot.Witness) (hw : w∈extra) (z : ℚ) (r : NoRoot.value z 1 w.2=0)
  | firstNets (h : ℤ) (pos : 0≤h) (rh : RH g h 2 8)
  | thirdNet (b : ℤ) (visits : 5≤b) (rh : RH g 0 8 b)
  | genusZero (o m : ℤ) (odd : 8≤o) (cap : m≤4) (count : o≤m+2)
  | ramified (h b : ℤ) (base : 1≤h) (branch : 1≤b) (rh : RH g h 2 b)

/-- Character coordinates are normalized by simultaneous negation. -/
structure Chart (g : ℕ) where
  x : ℤ
  y : ℤ
  xeven : 2∣x
  yeven : 2∣y
  norm : x^2+y^2≤8
  xsign : x≤0
  ysign : x=0 → y≤0
  nets : (report x y).2.2.2=true → Terminal g

theorem high {g : ℕ} (v : Chart g) : 2≤g := by
  cases v.nets (reduction v.xeven v.yeven v.norm v.xsign v.ysign) with
  | root w hw z r => exact (nonvanishing w hw z r).elim
  | firstNets h pos rh =>
    have := branch8 pos rh
    omega
  | thirdNet b visits rh =>
    have := branch6 visits rh
    omega
  | genusZero o m odd cap count => exact (unramified_test odd count cap).elim
  | ramified h b base branch rh =>
    unfold RH at rh
    omega

end D19.Octic

namespace D19.Census
open Affine

theorem finite_over {s : Set SignedPoint} {p : Set PlanePoint}
    (h : ∀ x∈s, forget x∈p) (fp : p.Finite) : s.Finite := by
  apply ((fp.prod (Set.finite_univ (α:=Bits))).image lift).subset
  intro z hz
  obtain ⟨w,rfl⟩ := surjective z
  have k := h _ hz
  rw [forget_lift] at k
  exact ⟨w,⟨k,Set.mem_univ _⟩,rfl⟩

variable {C : Type*} (X : Data C)

/-- Descent by density, linear congruence in the Picard group, and
projection to an affine equation. The hypothesis on octics includes
the geometric reduction to the terminal charts. -/
structure Descent where
  overQ : C → Prop
  dense : ∀ c, (X.points c).Infinite → overQ c
  parity : ∀ c, overQ c → ∃ f g a : ℤ, 2*a=(X.κ c:ℤ) ∧ (f+f+g+g+a+0)%2=0
  image : ∀ c, overQ c → (X.points c).Infinite →
    ∃ F : SmallPlane.Equation, 1≤F.totalDegree ∧ F.totalDegree=X.plane c ∧
      ∀ s∈X.points c, forget s∈SmallPlane.onPlane F
  eight : ∀ c, overQ c → X.κ c=8 → 5≤X.plane c → X.genus c≤1 →
    Nonempty (Octic.Chart (X.genus c))

variable {X}

theorem high_eight (D : Descent X) (c : C) (q : D.overQ c)
    (k : X.κ c=8) (p : 5≤X.plane c) : 2≤X.genus c := by
  by_contra! g
  obtain ⟨v⟩ := D.eight c q k p (by omega)
  exact (not_lt.mpr (Octic.high v)) g

def Faltings (X : Data C) := ∀ c, 2≤X.genus c → (X.points c).Finite

theorem infinite (A : Charts X) (D : Descent X) (f : Faltings X)
    (P : SmallPlane.Atlas) (pf : ∀ F lo hi, SmallPlane.Faltings (P F lo hi))
    (c : C) (inf : (X.points c).Infinite) :
    D.overQ c ∧ X.genus c≤1 ∧ 6≤X.plane c ∧ 4∣X.κ c ∧ 12≤X.κ c := by
  have q := D.dense c inf
  have g : X.genus c ≤ 1 := by
    by_contra! h
    exact inf (f c h)
  have p : 6≤X.plane c := by
    by_contra! h
    obtain ⟨F,lo,deg,w⟩ := D.image c q inf
    exact inf (finite_over w (SmallPlane.through_five P pf F lo (by omega)))
  have div : 4∣X.κ c := by
    obtain ⟨a,b,m,e,h⟩ := D.parity c q
    have := Canonical.degree_over_rat (a:=m) (b:=m) (t:=0) (f:=a) (g:=b) rfl rfl h
    omega
  have k : 6 < X.κ c := by
    by_contra! small
    have mem : c∈listed X 0 ∪ listed X 1 := by
      rcases (show X.genus c=0 ∨ X.genus c=1 by omega) with e|e
      · exact .inl ⟨e,.inl small⟩
      · exact .inr ⟨e,.inl small⟩
    apply inf
    rw [empty A c mem]
    exact Set.finite_empty
  have h : X.κ c ≠ 8 := fun ht =>
    (show ¬ 2≤X.genus c by omega) (high_eight D c q ht (by omega))
  exact ⟨q,g,p,div,by omega⟩

theorem through_eight (A : Charts X) (D : Descent X) (f : Faltings X)
    (P : SmallPlane.Atlas) (pf : ∀ F lo hi, SmallPlane.Faltings (P F lo hi))
    (c : C) (k : X.κ c≤8) : (X.points c).Finite := by
  by_contra h
  have := (infinite A D f P pf c h).2.2.2.2
  omega

end D19.Census
