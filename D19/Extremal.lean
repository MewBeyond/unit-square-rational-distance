import D19.GeneralHeight
import Mathlib.Algebra.Polynomial.Roots

/-! Local regularity and the global intersection obstruction to a nonzero
symmetric differential. In a homogeneous part of base degree d, group
the terms t^l (dt)^i by n = l+i. Replacing dt/ds by w(1+Z) leaves a
polynomial in 1+Z. The global degree input is recorded at the end. -/
namespace D19.Extremal
open Polynomial
variable {K : Type*} [Field K]

theorem translate {f : K[X]} {e : ℕ} (h : ∀ i < e, (f.comp (X+1)).coeff i = 0) :
    (X-1)^e ∣ f := by
  obtain ⟨q,hq⟩ := X_pow_dvd_iff.mpr h
  have eq := congrArg (fun r : K[X] => r.comp (X-1)) hq
  simp only [comp_assoc,add_comp,X_comp,one_comp,sub_add_cancel,comp_X,mul_comp,
    pow_comp] at eq
  exact ⟨_,eq⟩

/-- For the largest dt exponent B, the coordinate monomial s^a t^b
occurs in the block (a+b,b+B). Its coefficient is the leading coefficient. -/
theorem block_order (f : K[X]) (m B a b : ℕ) (hn : f.coeff B ≠ 0)
    (support : ∀ i, f.coeff i ≠ 0 → i ≤ B ∧ b+B ≤ i+(a+b))
    (regular : ∀ h, a+b+2*h<m → (f.comp (X+1)).coeff h = 0) :
    m ≤ 3*a+b := by
  let e := (m-(a+b)+1)/2
  have ht : (X-1)^e ∣ f := translate (fun i hi => regular i (by unfold e at hi; omega))
  have hx : X^(B-a) ∣ f := by
    rw [X_pow_dvd_iff]
    intro i hi
    by_contra h
    have := (support i h).2
    omega
  have hp : IsCoprime (X : K[X]) (X-1) := ⟨1,-1, by ring⟩
  have h0 : f≠0 := by rintro rfl; simp at hn
  have low := natDegree_le_of_dvd (hp.pow.mul_dvd hx ht) h0
  have hi : f.natDegree ≤ B := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    by_contra h
    exact hi.not_ge (support i h).1
  have nx : (X-(1:K[X])).natDegree=1 := by simpa using natDegree_X_sub_C (1:K)
  have nz : (X-(1:K[X]))≠0 := by intro h; simp [h] at nx
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ nz),natDegree_pow,
      natDegree_pow,natDegree_X,nx,mul_one,mul_one] at low
  unfold e at low
  omega

abbrev Series (K : Type*) := ℕ → ℕ → K

def Weighted (m : ℕ) (f : Series K) : Prop :=
  ∀ a b, 3*a+b<m → f a b=0

/-- The indicated coefficient of f=(A*s^2+B*t^2+C*s^2*t^2)*g.
The second chart of the node is not needed for a necessary condition. -/
def Factor (f g : Series K) : Prop :=
  ∃ A B C : K, B≠0 ∧ ∀ a b : ℕ,
    f a (b+2) = B*g a b +
      if 2≤a then A*g (a-2) (b+2)+C*g (a-2) b else 0

theorem peel {f g : Series K} {m : ℕ} (hf : Weighted m f) (p : Factor f g) :
    Weighted (m-2) g := by
  obtain ⟨A,B,C,nz,h⟩ := p
  intro a
  induction a using Nat.strong_induction_on with
  | h i ih =>
    intro j low
    have eq := h i j
    rw [hf i (j+2) (by omega)] at eq
    split at eq
    · rw [ih (i-2) (by omega) (j+2) (by omega), ih (i-2) (by omega) j (by omega)] at eq
      simpa [nz] using eq.symm
    · simpa [nz] using eq.symm

inductive Factors : ℕ → Series K → Series K → Prop
  | zero (f) : Factors 0 f f
  | step {e f g r} : Factor f g → Factors e g r → Factors (e+1) f r

theorem remove_all {f g : Series K} {m e : ℕ} (hf : Weighted m f) (p : Factors e f g) :
    Weighted (m-2*e) g := by
  induction p generalizing m with
  | zero => simpa using hf
  | @step e f g r h _ ih =>
    rw [show m-2*(e+1)=m-2-2*e by omega]
    exact ih (peel hf h)

/-- The regularity condition is the vanishing of the chart coefficients of
(dX)^(m-h) (dw)^h of negative order. The coefficient restrictions just
record that the powers of t are in [0,d] and the powers of dt are at most B. -/
structure Expansion (K : Type*) [Field K] (m B : ℕ) where
  block : ℕ → ℕ → K[X]
  support : ∀ d n i, (block d n).coeff i ≠ 0 → i ≤ B ∧ i ≤ n ∧ n ≤ i+d
  regular : ∀ d n h, d+2*h<m → ((block d n).comp (X+1)).coeff h=0

def Expansion.extreme {m B : ℕ} (p : Expansion K m B) : Series K :=
  fun a b => (p.block (a+b) (b+B)).coeff B

theorem Expansion.order {m B : ℕ} (p : Expansion K m B) : Weighted m p.extreme := by
  intro a b low
  by_contra h
  exact low.not_ge (block_order (p.block (a+b) (b+B)) m B a b h
    (fun i hi => ⟨(p.support _ _ i hi).1,(p.support _ _ i hi).2.2⟩) (p.regular _ _))

/-- Intersection data from a hypothetical nonzero section on the resolution.
The graph pulls back to a reduced divisor with 4*8*8 marked nodes.
The residual divisor contains none of its components. -/
structure ProductInput (K : Type*) [Field K] (m : ℕ) where
  B : ℕ
  power : ℕ
  bd : B ≤ m
  chart : Fin 256 → Expansion K m B
  residual : Fin 256 → Series K
  remove : ∀ i, Factors power (chart i).extreme (residual i)
  mu : Fin 256 → ℕ
  witness : ∀ i, ∃ a b, a+b=mu i ∧ residual i a b ≠ 0
  intersection : ℕ
  degrees : intersection + power*(2*16*16) = 8*(m-B)*16 + 8*B*16
  localBound : ∑ i, 2*mu i ≤ intersection

theorem contradiction {m : ℕ} (hm : 0<m) (D : ProductInput K m) : False := by
  have h (i : Fin 256) : 2*m ≤ 4*D.power+3*(2*D.mu i) := by
    have hg := remove_all (D.chart i).order (D.remove i)
    obtain ⟨a,b,eq,ne⟩ := D.witness i
    have lo : m-2*D.power ≤ 3*a+b := by
      by_contra! h
      exact ne (hg a b h)
    omega
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] at total
  rw [← Finset.mul_sum] at total
  have deg := D.degrees
  have bound := D.localBound
  have bd := D.bd
  omega

theorem vanish {V : Type*} [Zero V] {m : ℕ} (hm : 0<m)
    (bridge : ∀ s : V, s≠0 → Nonempty (ProductInput K m)) : ∀ s : V, s=0 := by
  intro s
  by_contra h
  exact contradiction hm (bridge s h).some

/-- Degree data for the extreme coefficient on two genus-five factors.
The 40 first-factor points form five groups of eight. For each one its
initial coefficient on the second factor is a nonzero B-canonical form.
If m=B all these forms agree up to a nonzero scalar, and it suffices to
take one first-factor point per group. -/
structure FibreInput (K : Type*) [Field K] (m : ℕ) where
  B : ℕ
  bd : B ≤ m
  chart : Fin 5 → Fin 8 → Fin 8 → Expansion K m B
  a : Fin 5 → Fin 8 → ℕ
  b : Fin 5 → Fin 8 → Fin 8 → ℕ
  witness : ∀ i p q, (chart i p q).extreme (a i p) (b i p q) ≠ 0
  vertical : ∑ i, ∑ p, a i p ≤ 8*(m-B)
  initial : ∀ i p, ∑ q, b i p q ≤ 8*B
  pure : B=m → ∑ i, ∑ q, b i 0 q ≤ 8*B

theorem fibre_contradiction {m : ℕ} (hm : 0<m) (D : FibreInput K m) : False := by
  have weight (i : Fin 5) (p q : Fin 8) : m ≤ 3*D.a i p + D.b i p q := by
    by_contra! h
    exact D.witness i p q ((D.chart i p q).order _ _ h)
  have visit (i : Fin 5) (p : Fin 8) : m-D.B ≤ 3*D.a i p := by
    have s := Finset.sum_le_sum (s:=Finset.univ) (fun q _ => weight i p q)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul] at s
    have := D.initial i p
    omega
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun p _ => visit i p))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    ← Finset.mul_sum] at total
  have vert := D.vertical
  have bd := D.bd
  have pure : D.B=m := by omega
  have zero : ∀ i, D.a i 0=0 := by
    intro i
    have hi := Finset.single_le_sum (f:=fun j => ∑ p, D.a j p)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hp := Finset.single_le_sum (f:=D.a i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ 0)
    have lt : D.a i 0 ≤ 8*(m-D.B) := hp.trans (hi.trans vert)
    omega
  have all (i : Fin 5) (q : Fin 8) : m ≤ D.b i 0 q := by
    have := weight i 0 q
    rw [zero] at this
    omega
  have last := (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun q _ => all i q))).trans (D.pure pure)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at last
  omega

theorem vanish_four {V : Type*} [Zero V] {m : ℕ} (hm : 0<m)
    (bridge : ∀ s : V, s≠0 → Nonempty (FibreInput K m)) : ∀ s : V, s=0 := by
  intro s
  by_contra h
  exact fibre_contradiction hm (bridge s h).some

end D19.Extremal
