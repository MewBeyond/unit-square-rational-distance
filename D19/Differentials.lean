import D19.Invariants

/-! Two BTVA lower bounds and the precise separation of geometric inputs. -/
namespace D19

/-- 108 times the RR term for the square. -/
def rr108 (m : ℤ) :=
  9*((2*m^3-m+1)*8-(2*m^3+6*m^2+3*m-1)*64)

def local108 (m : ℤ) :=
  16*m^3+48*m^2+
  if m%3 = 0 then 36*m else if m%3 = 1 then 36*m+8 else 12*m-20

theorem coefficients (m : ℤ) :
    rr108 m + 40*local108 m =
    -368*m^3-1536*m^2+
    if m%3=0 then -360*m+648 else if m%3=1 then -360*m+968 else -1320*m-152 := by
  unfold rr108 local108
  split_ifs <;> ring

theorem square_btv_negative (m : ℤ) (h : 3 ≤ m) :
    rr108 m + 40*local108 m < 0 := by
  rw [coefficients]
  have hp : 0 ≤ m^3 := pow_nonneg (by omega) _
  have hq := sq_nonneg m
  split_ifs <;> linarith

/-- Six residues of the local extension codimension, scaled by 108. -/
def obstruction108 (m : ℤ) :=
  11*m^3+33*m^2+
  if m%6=0 then 18*m else if m%6=1 then -9*m-35 else if m%6=2 then 42*m+20
  else if m%6=3 then -9*m-27 else if m%6=4 then 18*m-8 else 15*m-7

/-- 48 times a trace bound for reflexive sections. -/
def trace48 (m : ℤ) := 32*(m^3-m)+48*m+270*(m+1)

theorem trace_deficit (m : ℤ) (h : 2 ≤ m) :
    108*trace48 m < 48*40*obstruction108 m := by
  have ho : 11*m^3+33*m^2-9*m-35 ≤ obstruction108 m := by
    unfold obstruction108
    split_ifs <;> linarith
  have hs : 0 ≤ (m-2)^3 := pow_nonneg (by omega) _
  have ht := sq_nonneg (m-2)
  unfold trace48
  linarith

/-- Rank-one symbols on a curve. A contact of order e with a marked fibre
contributes 2(e-1)-e to the divisor of the twisted quadratic differential. -/
theorem marked_order (e : ℤ) (he : 0 < e) :
    2*(e-1)-e=e-2 ∧ (2*(e-1)-e<0 ↔ e=1) := by omega

theorem differential_hits (r g degree simple zeros : ℤ)
    (hz : 0 ≤ zeros) (divisor : zeros-simple=4*g-4-(r-3)*degree) :
    (r-3)*degree+4-4*g ≤ simple := by linarith

theorem square_contact (g a b u v joint : ℤ)
    (hu : a+4-4*g ≤ u) (hv : b+4-4*g ≤ v)
    (h₁ : u ≤ joint) (h₂ : v ≤ joint) :
    max a b + 4-4*g ≤ joint := by omega

/-- Geometric hypotheses are expressed for the set of integral curves on a
smooth projective surface. An element of C labels its image, not a parametrization. -/
structure Surface (C : Type*) where
  genus : C → ℕ
  degree : C → ℕ
  positive : ∀ c, 0 < degree c
  bigCanonical : Prop
  bigCotangent : Prop

namespace Surface
variable {C : Type*} (X : Surface C)
def low := {c : C | X.genus c ≤ 1}
def AQH := X.low.Finite

/-- External Bogomolov and nodal bigness criteria, with the coefficients
of the surface tied to the resolved grid data. -/
structure SymmetricInput (r : ℕ) : Prop where
  bog : X.bigCanonical → K2 r > euler r → X.bigCotangent
  btv : X.bigCanonical → 0 < btvNumerator r → X.bigCotangent
  leaves : X.bigCanonical → X.bigCotangent → X.AQH

theorem via_bog {r : ℕ} (h : 9 ≤ r) (gt : X.bigCanonical) (I : X.SymmetricInput r) : X.AQH :=
  I.leaves gt (I.bog gt ((chern_threshold r (by omega)).mpr h))

theorem via_btv {r : ℕ} (h : 6 ≤ r) (gt : X.bigCanonical) (I : X.SymmetricInput r) : X.AQH :=
  I.leaves gt (I.btv gt ((btv_threshold r (by omega)).mpr h))

/-- The curve case of the Witt-jet input (Proposition 14.2), plus
Bezout and bounded-degree rigidity on a general-type surface. -/
structure JetInput where
  H2 : ℕ
  d₀ : ℕ
  beta : ℝ
  properCut : C → Prop
  positive : 0 < beta
  jet : ∀ c, ¬properCut c → beta * X.degree c ≤ 2*(X.genus c : ℝ)-2
  bezout : ∀ c, properCut c → X.degree c ≤ H2*d₀
  rigidity : X.bigCanonical → ∀ n : ℕ, {c | X.genus c ≤ 1 ∧ X.degree c ≤ n}.Finite

theorem via_jets (gt : X.bigCanonical) (J : X.JetInput) : X.AQH := by
  apply (J.rigidity gt (J.H2*J.d₀)).subset
  intro c h
  change X.genus c ≤ 1 at h
  refine ⟨h,J.bezout c ?_⟩
  by_contra hn
  have hg : (X.genus c : ℝ) ≤ 1 := by exact_mod_cast h
  have hd : 0 < (X.degree c : ℝ) := by exact_mod_cast X.positive c
  linarith [J.jet c hn, mul_pos J.positive hd]

end Surface
end D19
