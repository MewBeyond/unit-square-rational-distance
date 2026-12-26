import D19.Effective

/-! A numerical supplement from the separate plane Mordell input.
Logarithms enter as real parameters. Natural powers retain their precise exponents. -/
noncomputable section
namespace D19.Plane

def majorant (D d : ℕ) (η disc : ℝ) :=
  (15*(D:ℝ)*d)^(2*10^9*d)*(1+η+disc)+(15*(D:ℝ)*d)^(4*10^16*d)

structure Model where
  totalDegree : ℕ
  fieldDegree : ℕ
  genus : ℕ
  absolutelyIrreducible : Prop
  transcendentalFirst : Prop
  onCurve : Prop
  coeffMax : ℝ
  discLog : ℝ
  hx : ℝ
  hy : ℝ

/-- Reading the explicit statement with a degree bound and an upper bound
on each absolute logarithmic coefficient height. -/
def EffectivePlane (eligible : Model → Prop) : Prop :=
  ∀ M, eligible M → M.absolutelyIrreducible → M.transcendentalFirst →
    2 ≤ M.genus → M.onCurve → ∀ D η, M.totalDegree ≤ D → M.coeffMax ≤ η →
    max M.hx M.hy ≤ majorant D M.fieldDegree η M.discLog

def projection (eligible : Model → Prop) (D d : ℕ) (η disc x : ℝ) : Prop :=
  ∃ M, eligible M ∧ M.absolutelyIrreducible ∧ M.transcendentalFirst ∧
    2 ≤ M.genus ∧ M.onCurve ∧ M.totalDegree ≤ D ∧ M.coeffMax ≤ η ∧
    M.fieldDegree=d ∧ M.discLog=disc ∧ M.hx=x

variable {eligible : Model → Prop} {D d : ℕ} {η disc x : ℝ}

theorem coordinate_bound (plane : EffectivePlane eligible)
    (p : projection eligible D d η disc x) : x ≤ majorant D d η disc := by
  obtain ⟨M,hm,hi,ht,hg,hp,hd,he,rfl,rfl,rfl⟩ := p
  exact (le_max_left M.hx M.hy).trans (plane M hm hi ht hg hp D η hd he)

def recover (eligible : Model → Prop) (D d : ℕ) (η disc logTwo x : ℝ) : Prop :=
  projection eligible D d η disc x ∨
  ∃ u v, projection eligible D d η disc u ∧ projection eligible D d η disc v ∧
    x ≤ u+v+logTwo

theorem recover_bound {logTwo : ℝ} (plane : EffectivePlane eligible)
    (p : recover eligible D d η disc logTwo x)
    (hl : 0 ≤ logTwo) (hx : 0 ≤ x) :
    x ≤ 2*majorant D d η disc + logTwo := by
  rcases p with p|⟨u,v,hu,hv,h⟩
  · linarith [coordinate_bound plane p]
  · linarith [coordinate_bound plane hu, coordinate_bound plane hv]

theorem chow_bound {m : ℕ} {logTwo H : ℝ} (plane : EffectivePlane eligible)
    (hl : 0 ≤ logTwo) (f : Fin m → ℝ) (hf : ∀ j, 0 ≤ f j)
    (ps : ∀ j, recover eligible D d η disc logTwo (f j))
    (joint : H ≤ ∑ j, f j) :
    H ≤ m*(2*majorant D d η disc + logTwo) := by
  apply joint.trans
  have le := Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => recover_bound plane (ps j) hl (hf j))
  simpa using le

/-- n = q*2^r. heightData is the sum of the pencil and centre heights.
logNorm = log(1+6*(r+1)*n^2), logSix = log 6. -/
theorem pencil_bound {n : ℕ} {heightData logNorm logSix H : ℝ}
    (plane : EffectivePlane eligible)
    (p : projection eligible n d (n*(heightData+logNorm)) disc x)
    (transfer : H ≤ x+heightData+logSix) :
    H ≤ majorant n d (n*(heightData+logNorm)) disc + heightData+logSix := by
  linarith [coordinate_bound plane p]

/-- Rational homogeneous representatives in a certified finite integer box. -/
abbrev Box (m B : ℕ) := Fin (m+1) → Fin (2*B+1)
theorem box_count (m B : ℕ) : Fintype.card (Box m B) = (2*B+1)^(m+1) := by
  simp [Box]

theorem box_finite {P : Type*} {m B : ℕ} {S : Set P} (decode : Box m B → P)
    (covers : ∀ p ∈ S, ∃ v, decode v=p) : S.Finite :=
  (Set.finite_range decode).subset (fun p hp => covers p hp)

end D19.Plane
end
