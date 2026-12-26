import D19.FivePairs
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Finite sets for rational plane equations. The data provide the geometric
component decomposition and the reduction to the algebraic obstructions.
Faltings and a uniform count bound are separate parameters. -/
namespace D19.SmallPlane
open Affine

abbrev Equation := MvPolynomial (Fin 2) ℚ
def onPlane (F : Equation) : Set PlanePoint :=
  {p | MvPolynomial.eval (fun j : Fin 2 => if j=0 then p.val.1 else p.val.2) F=0}

/-- Terminal charts from the geometric arguments. The implications that
produce a chart are external data. Each listed contradiction is local. -/
inductive LowCase (p : PlanePoint) : Prop
  | graph (w : Point ℚ) (pt : w.onX) (ht : w.t=1)
      (pos : (w.x,w.y)=p.val) (test : w.known)
  | cubic (K : Type) [Field K] [CharZero K] (u : PlaneCubic.Incidence K)
  | eliminant (w : NoRoot.Witness) (hw : w ∈ QuarticWitnesses.witnesses)
      (z : ℚ) (root : NoRoot.value z 1 w.2=0)
  | multiple (a b : ℚ) (real : a^2-b^2= -8) (imag : 2*a*b=0)
  | repeated (n₀ n₁ n₂ n₃ x y : ℤ)
      (lo : 4≤n₀+n₁+n₂+n₃) (u : n₃≤4) (pos : 0≤n₀)
      (a : 0≤x) (b : 0≤y) (e : x+y=4)
      (fixed : 4*x*y+n₀≤n₃)
      (adj : n₀+n₁+n₂+n₃+2*(x^2+y^2)≤32)
  | triple (a b c d z w : ℕ) (ha : a∈List.range 4) (hb : b∈List.range 4)
      (hc : c∈List.range 4) (hd : d∈List.range 4) (hz : z∈List.range 2)
      (hw : w∈[0,2,4]) (bad : QuarticCases.tripleTest a b c d z w=false)
  | ratio (K : Type) [Field K] [CharZero K] (i u v a c : K) (hi : i^2= -1)
      (nz : 8*(1+i)*a*c≠0)
      (first : u^2=8*(1+i)*a*c) (second : v^2=8*i*(1+i)*a*c)
      (x y : ℚ) (rep : v/u=(x:K)+i*(y:K))

  | sign (K : Type) [Field K] [CharZero K] (i : K) (hi : i^2= -1)
      (x y : ℚ) (eq : ((x:K)+i*y)^2=i ∨ ((x:K)+i*y)^2= -i)
  | count (b : ℕ) (ram : b≤4) (test : b=6 ∨ b=10)
  | rank (n : ℕ) (data : Five.Certificate n)
  | decic (x y : ℚ) (m n b : ℕ) (p0 : 2*x-2*y+1≠0)
      (ord : 4*(x-y)^2+(4*x+1)^2≠0 → 4*(y-x-1)^2+(4*x-1)^2≠0 → 5≤m+3*n)
      (sieve : 1<m → QuinticGrid.singular x y) (smooth : n≤1)
      (test : QuinticGrid.exception x y → b=10) (ram : b≤4)
  | pairs (first : Bool) (a b : ℚ) (odd u m n : ℕ)
      (p0 : a+b≠0) (total : 2*u+odd=14) (ram : odd≤4)
      (ord : u≤m+3*n+1) (clean : Five.weight first a b≠0 → u≤m+3*n)
      (smoothM : m≤1) (smoothN : n≤1)
      (cop : first=true → a=0 ∨ b=0 → m=0 ∨ n=0)
  | adjacent (K : Type) [Field K] [CharZero K] (i x c : K)
      (nz : i*x≠0) (a : c=x) (b : -i*c=i*x)

theorem exclude {p : PlanePoint} (h : LowCase p) : False := by
  cases h with
  | graph w pt ht _ test => exact Point.excludes test pt ht
  | cubic _ e => exact PlaneCubic.no_incidence e
  | eliminant w hw z h => exact QuarticWitnesses.nonvanishing w hw z h
  | multiple a b h e => exact QuarticCases.no_adjacent a b h e
  | repeated _ _ _ _ _ _ a b c d e f g h => exact QuarticCases.single_repeat a b c d e f g h
  | triple a b c d z w ha hb hc hd hz hw bad =>
    have h := QuarticCases.triple_vertex.2
    simp only [QuarticCases.triples,List.all_eq_true] at h
    have never := h a ha b hb c hc d hd z hz w hw
    rw [bad] at never
    contradiction
  | ratio _ i u v a c hi hn f g x y e => exact QuarticCases.harmonic_ratio hi hn f g x y e

  | sign _ i hi x y e => exact QuinticGrid.imaginary_nonsquare hi x y e
  | count b h t => omega
  | rank _ c => exact Five.rule c
  | decic _ _ _ _ _ e a b c d h => exact QuinticGrid.decic e a b c d h
  | pairs _ _ _ _ _ _ _ p0 count ram ord clean m n cop =>
    exact Five.paired p0 count ram ord clean m n cop
  | adjacent _ _ _ _ nz a b => exact Five.rotation nz a b

/-- One selected component over each contributing plane component.
An element of piece i is a smooth rational-distance point which lifts
to a rational point on that normalization. Pad by empty sets. -/
structure Pieces (F : Equation) where
  singular : Set PlanePoint
  singularFinite : singular.Finite
  defect : singular.ncard≤10
  piece : Fin 5 → Set PlanePoint
  cover : onPlane F ⊆ singular ∪ ⋃ i, piece i
  genus : Fin 5 → ℕ
  descent : ∀ i, genus i≤1 → ∀ p∈piece i, LowCase p
  genusFormula : ∀ i, (piece i).Nonempty → ∃ h n b : ℤ,
    0≤h ∧ h≤6 ∧ 0<n ∧ n≤16 ∧ 0≤b ∧ b≤40 ∧ RH (genus i) h n b

variable {F : Equation} (P : Pieces F)

theorem genus_ceiling {i : Fin 5} (e : (P.piece i).Nonempty) :
    2≤P.genus i ∧ P.genus i≤241 := by
  obtain ⟨h,n,b,_,hh,hn,he,_,hb,f⟩ := P.genusFormula i e
  unfold RH at f
  have t : 4*(h-1)+b≤60 := by omega
  have := mul_le_mul_of_nonneg_left t hn.le
  refine ⟨?_,by omega⟩
  by_contra ht
  obtain ⟨p,hp⟩ := e
  exact exclude (P.descent i (by omega) p hp)

def Faltings : Prop := ∀ i, 2≤P.genus i → (P.piece i).Finite

theorem pointwise (f : Faltings P) (i : Fin 5) : (P.piece i).Finite := by
  rcases (P.piece i).eq_empty_or_nonempty with he|he
  · rw [he]; exact Set.finite_empty
  · exact f i (genus_ceiling P he).1

theorem finite (f : Faltings P) : (onPlane F).Finite :=
  (P.singularFinite.union (Set.finite_iUnion (pointwise P f))).subset P.cover

theorem count (f : Faltings P) (n : ℕ)
    (u : ∀ i, 2≤P.genus i → P.genus i≤241 → (P.piece i).ncard≤n) :
    (onPlane F).ncard≤10+5*n := by
  have bound (i : Fin 5) : (P.piece i).ncard≤n := by
    rcases (P.piece i).eq_empty_or_nonempty with he|he
    · simp [he]
    · have h := genus_ceiling P he
      exact u i h.1 h.2
  have b : (⋃ i, P.piece i).ncard ≤ 5*n := by
    simpa using finite_union_bound Finset.univ P.piece n bound
  apply (Set.ncard_le_ncard P.cover
    (P.singularFinite.union (Set.finite_iUnion (pointwise P f)))).trans
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add P.defect b)

/-- The supplied atlas includes normalization, specialization of the
quartic and quintic eliminations and geometric-to-algebraic case reduction. -/
def Atlas := ∀ F : Equation, 1≤F.totalDegree → F.totalDegree≤5 → Pieces F

theorem through_five (A : Atlas)
    (falt : ∀ F lo hi, Faltings (A F lo hi)) :
    ∀ F : Equation, 1≤F.totalDegree → F.totalDegree≤5 → (onPlane F).Finite :=
  fun F lo hi => finite (A F lo hi) (falt F lo hi)

end D19.SmallPlane
