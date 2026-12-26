import D19.Graphs

/-! Absolute logarithmic heights. The abstract family is indexed by presentations.
Only the empty marking specialization of Theorem C is used. -/
namespace D19.Heights

structure Bounds where
  fieldDegree : ℕ
  ambient : ℕ
  degree : ℕ
  equations : ℕ
  maxForm : ℕ
  pos : 0 < degree

structure Presentation where
  fieldDegree : ℕ
  ambient : ℕ
  degree : ℕ
  genus : ℕ
  formHeights : List ℝ
  maxForm : ℕ
  disc : ℝ
  smooth : Prop
  geometricallyIntegral : Prop
  schemeCut : Prop

def suitable (c : Presentation) (B : Bounds) : Prop :=
  c.smooth ∧ c.geometricallyIntegral ∧ c.schemeCut ∧
  0 < c.degree ∧ c.degree ≤ B.degree ∧ c.fieldDegree ≤ B.fieldDegree ∧
  c.ambient ≤ B.ambient ∧ c.formHeights.length ≤ B.equations ∧ c.maxForm ≤ B.maxForm

def cost (c : Presentation) := 1 + c.formHeights.sum + c.disc

variable {P : Type*}

/-- An input about a family of presentations and their rational points.
The existential constant precedes both the presentation and the point. -/
def TheoremC (point : Presentation → P → Prop) (h : P → ℝ) : Prop :=
  ∀ B : Bounds, ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧
    ∀ c : Presentation, suitable c B → ∀ p, point c p →
      ((2*(c.genus:ℝ)-2)/c.degree-η)*h p ≤ A*cost c

theorem coefficient {N D g : ℝ} (hn : 0 < N) (hd : N ≤ D) (hg : 2 ≤ g) :
    1/D ≤ (2*g-2)/N-1/D := by
  have hd' := hn.trans_le hd
  have a : 2/D ≤ (2*g-2)/N := by
    rw [div_le_div_iff₀ hd' hn]
    nlinarith
  rw [le_sub_iff_add_le,← add_div]
  norm_num
  exact a

theorem height_factor {N D g h x : ℝ}
    (hn : 0 < N) (hd : N ≤ D) (hg : 2 ≤ g) (hh : 0 ≤ h)
    (bound : ((2*g-2)/N-1/D)*h ≤ x) : h ≤ D*x := by
  have he := (mul_le_mul_of_nonneg_right (coefficient hn hd hg) hh).trans bound
  rw [one_div,inv_mul_le_iff₀ (hn.trans_le hd)] at he
  exact he

theorem uniform {point : Presentation → P → Prop} {h : P → ℝ}
    (tc : TheoremC point h) (nonneg : ∀ p, 0 ≤ h p) (B : Bounds) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ c : Presentation, suitable c B → 2 ≤ c.genus →
      ∀ p, point c p → h p ≤ B.degree*(A*cost c) := by
  have hD : 0 < (B.degree:ℝ) := by exact_mod_cast B.pos
  obtain ⟨A,hA,hb⟩ := tc B (1/B.degree) (by positivity)
  refine ⟨A,hA,?_⟩
  intro c hc hg p hp
  have hn : 0 < (c.degree:ℝ) := by exact_mod_cast hc.2.2.2.1
  have hd : (c.degree:ℝ) ≤ B.degree := by exact_mod_cast hc.2.2.2.2.1
  have hg' : 2 ≤ (c.genus:ℝ) := by exact_mod_cast hg
  exact height_factor hn hd hg' (nonneg p) (hb c hc p hp)

/-- max-norm Segre height gives h(image) ≤ h(graph). The singular points
use their own finite-projection estimate. -/
theorem normalization_transfer {D A L S h H : ℝ}
    (hd : 0 ≤ D) (ha : 0 ≤ A) (hH : 0 ≤ H)
    (split : (∃ hg c : ℝ, h≤hg ∧ hg≤D*(A*c) ∧ c≤L*H) ∨ h≤S*H) :
    h ≤ max (D*A*L) S * H := by
  rcases split with ⟨hg,c,h₁,h₂,h₃⟩ | h
  · apply le_trans (h₁.trans h₂)
    rw [← mul_assoc]
    have e := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hd ha)
    rw [← mul_assoc] at e
    exact e.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hH)
  · exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hH)

def Northcott (h : P → ℝ) : Prop := ∀ m, {p | h p ≤ m}.Finite

theorem fibre_finite {h : P → ℝ} (north : Northcott h)
    (S : Set P) (M : ℝ) (bound : ∀ p ∈ S, h p ≤ M) : S.Finite :=
  (north M).subset (fun p hp => bound p hp)

theorem bounded_family {T : Type*} {h : P → ℝ} (north : Northcott h)
    (base : T → ℝ) (family : T → Set P) {A : ℝ} (ha : 0 ≤ A)
    (bound : ∀ t, ∀ p ∈ family t, h p ≤ A*(1+base t)) (M : ℝ) :
    {p | ∃ t, base t ≤ M ∧ p ∈ family t}.Finite := by
  apply (north (A*(1+M))).subset
  rintro p ⟨t,ht,hp⟩
  exact (bound t p hp).trans (mul_le_mul_of_nonneg_left (by linarith) ha)

/-- The coordinate-parameter contribution survives the curve estimate. -/
theorem coordinate_estimate {h hY t D A F H : ℝ} (hd : 0 ≤ D) (ha : 0 ≤ A)
    (embed : h ≤ hY+t) (family : hY ≤ D*(A*F)) (eqs : F≤H) :
    h ≤ t+D*A*H := by
  have e := mul_le_mul_of_nonneg_left eqs (mul_nonneg hd ha)
  linarith

end D19.Heights
