import D19.Ends
import D19.Moving

/-! A separate surface input gives the radical bound. The quantitative
degree test uses the boundary, including for curves of genus zero. -/

namespace D19.Radical

theorem small_degree {d a : ℕ} (cost : 16*a+80≤32*d) : a+5≤2*d := by omega

theorem ends {g s e : ℕ} (low : g≤1) (some : 0<s) (pos : 0<e)
    (inertia : e ∣ 2*s) (outside : g=0 → 3≤s)
    (rational : g=0 → e=1 ∨ e=2 ∨ e=4) :
    0<2*g+s-2 ∧ e≤2*(2*g+s-2) := by
  by_cases h : g=0
  · have z := outside h
    rcases rational h with rfl|rfl|rfl <;> omega
  · have := Nat.le_of_dvd (show 0<2*s by omega) inertia
    omega

structure Curve (d : ℕ) where
  g : ℕ
  s : ℕ
  N : ℕ
  some : 0 < s
  outside : g=0 → 3≤s
  high : 2 ≤ g → N ≤ 4*d*(2*g-2)
  low : g≤1 → ∃ e a, 0<e ∧ e ∣ 2*s ∧ (g=0 → e=1 ∨ e=2 ∨ e=4) ∧
    N ≤ e*a ∧ (a=1 ∨ 16*a+80≤32*d)

theorem positive {d : ℕ} (large : 5 ≤ d) (C : Curve d) :
    C.N < 4*d*(2*C.g+C.s-2) := by
  have s := C.some
  by_cases hg : C.g ≤ 1
  · obtain ⟨e,a,ep,div,r,g,f⟩ := C.low hg
    obtain ⟨k,u⟩ := ends hg s ep div C.outside r
    have b : a < 2*d := by omega
    apply lt_of_le_of_lt g
    apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_le_of_lt u b (by omega))
    ring
  · apply lt_of_le_of_lt (C.high (by omega))
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

theorem cancellation {M L h δ R : ℝ} (pos : 0<M)
    (vojta : L ≤ δ+R+(M*L-h)/M+1) :
    h ≤ M*(1+δ+R) := by
  have v := mul_le_mul_of_nonneg_right vojta pos.le
  rw [add_mul,add_mul,div_mul_cancel₀ _ pos.ne'] at v
  linarith

variable {P : Type*}

/-- Theorem A on the projective surface and the residual curves, with
A = M(K + D) - L. Only a finite-height remainder is needed here. The
cover and the identification of the contact count are geometric inputs. -/
def Reduction (S : Set P) (h δ R : P → ℝ) (d : ℕ) :=
  (∀ C : Curve d, C.N < 4*d*(2*C.g+C.s-2)) →
  ∃ B : ℝ, ∀ p ∈ S, h p ≤ B ∨ ∃ L : ℝ,
    L ≤ δ p+R p+(4*d*L-h p)/(4*d)+1

theorem uniform {S : Set P} {h δ R : P → ℝ} {d : ℕ} (large : 5 ≤ d)
    (disc : ∀ p ∈ S, 0 ≤ δ p) (rad : ∀ p ∈ S, 0 ≤ R p)
    (red : Reduction S h δ R d) :
    ∃ C : ℝ, ∀ p ∈ S, h p ≤ C+4*d*(δ p+R p) := by
  obtain ⟨B,b⟩ := red (positive large)
  have dp : 0 < (4:ℝ)*d := by
    have : 0<d := by omega
    positivity
  refine ⟨max B (4*d),?_⟩
  intro p hp
  rcases b p hp with e|⟨L,v⟩
  · exact le_trans (e.trans (le_max_left _ _)) (le_add_of_nonneg_right
      (mul_nonneg dp.le (add_nonneg (disc _ hp) (rad _ hp))))
  · linarith only [cancellation dp v,le_max_right B ((4:ℝ)*d)]

theorem fixed_primes {S : Set P} {h δ R : P → ℝ} (north : Heights.Northcott h)
    (disc : ∀ p ∈ S, 0 ≤ δ p) (rad : ∀ p ∈ S, 0 ≤ R p)
    (red : Reduction S h δ R Jet.cutDegree) (D : ℝ) :
    {p | p ∈ S ∧ δ p+R p≤D}.Finite := by
  obtain ⟨C,u⟩ := uniform (le_trans (by decide) Jet.cut_min) disc rad red
  apply (north (C+4*(Jet.cutDegree:ℝ)*D)).subset
  rintro p ⟨hS,hD⟩
  have pos : 0 ≤ 4*(Jet.cutDegree:ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  exact (u p hS).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD pos))

end D19.Radical
