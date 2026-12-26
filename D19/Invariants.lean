import D19.Local

/-! Intersection-theoretic deductions. The geometric inputs are listed as fields.
We keep integral multiples of divisors and Euler characteristics. -/
namespace D19

def scale (r : ℕ) : ℤ := 2^(r-2)
def nodes (r : ℕ) : ℤ := 2*scale r*(r+1 : ℤ)
def K2 (r : ℕ) : ℤ := 2*scale r*(r-3 : ℤ)^2
def euler (r : ℕ) : ℤ := scale r*((r:ℤ)^2-3*r+12)
def chi (r : ℕ) : ℤ := (scale r*((r:ℤ)^2-5*r+10))/4
def genusP (r : ℕ) := chi r - 1

theorem scale_pos (r : ℕ) : 0 < scale r := by unfold scale; positivity

/-- Degree-two truncation of the total Chern class for (2,...,2,4). -/
theorem ci_terms (r : ℤ) :
    (r+1)-2*(r-3)-4 = 3-r ∧
    (r+1)*r-2*(r+1)*(2*(r-3)+4)+4*(r-3)*(r-2)+16*(r-3)+32 =
    r^2-3*r+12 := by constructor <;> ring

/-- The raw (2,2,2,2) smoothing, compared to the discrepancy calculation. -/
theorem raw_comparison :
    (7-8 : ℤ) = -1 ∧ (21-7*8+40 : ℤ)*16=80 ∧
    K2 4=16-2*4 ∧ chi 4=(16+80)/12-2 ∧ euler 4=12*chi 4 - K2 4 := by
  decide

theorem quartic_adjunction (self deg g : ℤ) (h : deg=2*2) (n : self= -deg)
    (genus : 2*g-2=(2+2-4)*deg) : self= -4 ∧ g=1 := by omega

theorem discrepancy (m : ℤ) (adj : (-4)*m=4) : m= -1 := by omega

/-- Cells off the grid, on one line, at unequal labels and at equal labels.
Each last point contributes the Euler characteristic of a projective line. -/
def cellSum (n z : ℤ) : ℤ :=
  4*n*(2-z)^2 + 2*z*(2-z)*(2*n) + z*(z-1)*n + z*(2*n)*2

theorem cell_count (r : ℕ) : cellSum (scale r) (r+1) = euler r := by
  unfold cellSum euler
  ring

theorem node_total (r : ℕ) (h : 4 ≤ r) :
    (r+1 : ℤ)*2^(r-1) = nodes r := by
  unfold nodes scale
  rw [show r-1=(r-2)+1 by omega,pow_succ]
  ring

theorem noether (r : ℕ) (h : 4 ≤ r) : K2 r + euler r = 12*chi r := by
  have hs : scale r = 4*2^(r-4) := by
    unfold scale
    rw [show r - 2 = 2+(r-4) by omega,pow_add]; ring
  unfold K2 euler chi
  rw [hs,mul_assoc (4:ℤ) _ ((r:ℤ)^2-5*r+10),Int.mul_ediv_cancel_left _ (by decide : (4:ℤ) ≠ 0)]
  ring

/-- Pull a regular one-form back to the product and descend its invariant
components to the two base lines. These maps and their injectivity, the
vanishing on a line and Hodge symmetry are geometric inputs. -/
structure FormDescent (q : ℤ) where
  forms : Type
  invA : Type
  invB : Type
  base : Type
  pull : forms → invA × invB
  faithful : Function.Injective pull
  downA : invA → base
  downB : invB → base
  injA : Function.Injective downA
  injB : Function.Injective downB
  line : Subsingleton base
  hodge : Subsingleton forms → q=0

theorem irregularity {q : ℤ} (d : FormDescent q) : q=0 := by
  apply d.hodge
  constructor
  intro x y
  apply d.faithful
  exact Prod.ext (d.injA (d.line.elim _ _)) (d.injB (d.line.elim _ _))

/-- Numerical data on a resolution with crepant nodes, with q computed
by descent of one-forms to the two quotient lines. -/
structure Resolution (r : ℕ) where
  k : ℤ
  e : ℤ
  hol : ℤ
  pg : ℤ
  q : ℤ
  branch : 4*k = 4*scale r*(2*(r-3 : ℤ)^2)
  stratification : e = cellSum (scale r) (r+1)
  rr : 12*hol = k+e
  duality : hol = 1-q+pg
  descent : FormDescent q
  curves : Type
  self : curves → ℤ
  canonical : curves → ℤ
  rationalSmooth : curves → Prop
  pullback : ∀ c, ∃ n : ℕ, 2*canonical c = (r-3 : ℤ)*n
  adjunction : ∀ c, rationalSmooth c → canonical c+self c= -2

theorem resolve {r : ℕ} (h : 4 ≤ r) (s : Resolution r) :
    s.k=K2 r ∧ s.e=euler r ∧ s.hol=chi r ∧ s.pg=genusP r ∧ s.q=0 := by
  have hk : s.k=K2 r := by unfold K2; linarith [s.branch]
  have he := s.stratification.trans (cell_count r)
  have hh := noether r h
  have hq := irregularity s.descent
  have hd := s.duality
  have hr := s.rr
  unfold genusP
  omega

theorem nef_minimal {r : ℕ} (h : 4 ≤ r) (s : Resolution r) :
    0 < s.k ∧ (∀ c, 0 ≤ s.canonical c) ∧
      ¬∃ c, s.rationalSmooth c ∧ s.self c = -1 := by
  have h₀ : 0 < (r-3 : ℤ) := by omega
  have nef (c) : 0 ≤ s.canonical c := by
    obtain ⟨n,hn⟩ := s.pullback c
    have : 0 ≤ (r-3 : ℤ)*(n:ℤ) := by positivity
    omega
  refine ⟨?_,nef,?_⟩
  · rw [(resolve h s).1]
    unfold K2
    have := scale_pos r
    positivity
  · rintro ⟨c,hc,hself⟩
    have := s.adjunction c hc
    have := nef c
    omega

theorem square_data : nodes 4=40 ∧ K2 4=8 ∧ euler 4=64 ∧
    chi 4=6 ∧ genusP 4=5 ∧ ¬ K2 4>euler 4 := by decide

theorem chern_difference (r : ℕ) :
    K2 r - euler r = scale r*((r:ℤ)^2-9*r+6) := by
  unfold K2 euler
  ring

theorem chern_threshold (r : ℕ) (h : 4 ≤ r) :
    K2 r > euler r ↔ 9 ≤ r := by
  rw [gt_iff_lt,← sub_pos,chern_difference,mul_pos_iff_of_pos_left (scale_pos r)]
  constructor
  · intro he
    by_contra hn
    have h₁ : 0 ≤ (r-4:ℤ) := by omega
    have h₂ : 0 ≤ (8-r:ℤ) := by omega
    nlinarith [mul_nonneg h₁ h₂]
  · intro hr
    have : 0 ≤ (r-9:ℤ) := by omega
    nlinarith [mul_nonneg (Int.natCast_nonneg r) this]

def btvNumerator (r : ℕ) := 9*(K2 r-euler r)+8*nodes r

theorem btv_expansion (r : ℕ) :
    btvNumerator r = scale r*(9*(r:ℤ)^2-65*r+70) := by
  unfold btvNumerator nodes
  rw [chern_difference]
  ring

theorem btv_threshold (r : ℕ) (h : 4 ≤ r) :
    0 < btvNumerator r ↔ 6 ≤ r := by
  rw [btv_expansion,mul_pos_iff_of_pos_left (scale_pos r)]
  constructor
  · intro he
    by_contra hn
    have h₁ : 0 ≤ (r-4:ℤ) := by omega
    have h₂ : 0 ≤ (5-r:ℤ) := by omega
    nlinarith [mul_nonneg h₁ h₂]
  · intro hr
    have : 0 ≤ (r-6:ℤ) := by omega
    nlinarith [sq_nonneg (r-6:ℤ)]

end D19
