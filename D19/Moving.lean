import D19.SurfaceDegree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! The geometric slope independent of r, a torsion test for discarded
genus-one fibres, and a discriminant coefficient stable under descent. -/

namespace D19.Jet

theorem cut_min : 5000000 ≤ cutDegree := by decide +kernel

theorem slope_all {d r g H e a u : ℕ} (large : 5000000≤d) (hg : 2≤g)
    (pull : H=e*a) (rh : 4*(g-1)=e*u)
    (orbit : 2500000*(2*g-2)<H → a=1 ∨ 2^r*a≤2^(r+1)*d) :
    H ≤ 4*d*(2*g-2) := by
  by_cases low : H ≤ 2500000*(2*g-2)
  · exact le_trans low (Nat.mul_le_mul_right _ (by omega))
  have b : a ≤ 2*d := by
    rcases orbit (by omega) with h|h
    · omega
    · rw [pow_succ,mul_assoc] at h
      exact Nat.le_of_mul_le_mul_left h (by positivity)
  have up : 0 < u := by
    by_contra! n
    rw [show u=0 by omega,mul_zero] at rh
    omega
  have ep : e ≤ 4*(g-1) := by
    rw [rh]
    exact Nat.le_mul_of_pos_right e up
  rw [pull]
  apply le_trans (Nat.mul_le_mul ep b)
  rw [show 2*g-2=2*(g-1) by omega]
  exact le_of_eq (by ring)

theorem curve_rr {g H D d : ℕ} (hg : 2 ≤ g) (raw : D ≤ H) (slope : H ≤ 4*d*(2*g-2)) :
    D+g ≤ (4*d+1)*(2*g-2) := by
  rw [add_mul,one_mul]
  omega

end D19.Jet

namespace D19.Moving

def torsionCap (d : ℕ) := 130 * 5^d * (3*d)^6

/-- [P, Corollary 1.8] applied to every prime-power part of the order n. -/
def Parent (n d : ℕ) : Prop :=
  ∀ p k : ℕ, p.Prime → 0<k → p^k ∣ n →
    p^k ≤ if p=2 then 129*(3^d-1)*(3*d)^6
      else if p=3 then 65*(5^d-1)*(2*d)^6 else 65*(3^d-1)*(2*d)^6

theorem annihilator {n d D : ℕ} (bd : d≤D) (T : Parent n d) :
    n ∣ (torsionCap D).factorial := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  cases k with
  | zero => simp
  | succ k =>
    have q : 3^d-1 ≤ 5^D := by
      exact le_trans (Nat.sub_le _ _) (le_trans (Nat.pow_le_pow_left (by decide : 3≤5) _)
        (Nat.pow_le_pow_right (by decide) bd))
    have q' : 5^d-1 ≤ 5^D := le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) bd)
    have u : (3*d)^6 ≤ (3*D)^6 := Nat.pow_le_pow_left (by omega) _
    have u' : (2*d)^6 ≤ (3*D)^6 := Nat.pow_le_pow_left (by omega) _
    apply Nat.dvd_factorial (pow_pos hp.pos _)
    apply le_trans (T p _ hp (Nat.succ_pos k) hk)
    unfold torsionCap
    split
    · exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) q) u
    split
    · exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) q') u'
    · exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) q) u'

end D19.Moving

namespace D19.Effective

def Controlled (d : ℕ) : Plan → Prop
  | .leaf _ _ => True
  | .step m _ _ q => m ≤ 4*d+1 ∧ Controlled d q
  | .union q r => Controlled d q ∧ Controlled d r

def separated (d C : ℕ) (p : Datum) :=
  p.h ≤ C*(1+p.t)+(8*d+2)*p.delta

theorem larger {d a b : ℕ} {p : Datum} (h : separated d a p) (le : a≤b) :
    separated d b p := by
  refine le_trans h (add_le_add_right ?_ _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by linarith [p.ht])

theorem moving_bound {d : ℕ} (q : Plan) {S : Set Datum} (valid : Valid q S)
    (ctrl : Controlled d q) : ∀ p ∈ S, separated d q.bound p := by
  induction q generalizing S with
  | leaf e c =>
    rw [Valid] at valid
    intro p hp
    unfold separated
    rw [Plan.bound]
    push_cast
    have b : 0 ≤ (8*(d:ℝ)+2)*p.delta :=
      mul_nonneg (by positivity) p.hd
    linarith [valid p hp,Nat.cast_nonneg (α:=ℝ) e,mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) p.ht]
  | step m b c q ih =>
    rw [Valid] at valid
    rw [Controlled] at ctrl
    obtain ⟨E,hE,sub⟩ := valid
    intro p hp
    rw [Plan.bound]
    rcases sub p hp with h|h
    · exact larger (ih hE ctrl.2 p h) (le_max_right _ _)
    · apply larger (a:=2*(m+b+c)+1) _ (le_max_left _ _)
      unfold separated
      push_cast
      have disc : 2*(m:ℝ) ≤ 8*d+2 := by exact_mod_cast (show 2*m ≤ 8*d+2 by omega)
      have main := outside_estimate h
      have extra : 0 ≤ (2*m+2*(c:ℝ))*p.t := mul_nonneg (by positivity) p.ht
      linarith [mul_le_mul_of_nonneg_right disc p.hd,Nat.cast_nonneg (α:=ℝ) b]
  | union q r ihq ihr =>
    rw [Valid] at valid
    rw [Controlled] at ctrl
    obtain ⟨S₁,S₂,v₁,v₂,sub⟩ := valid
    intro p hp
    rw [Plan.bound]
    rcases sub hp with h|h
    · exact larger (ihq v₁ ctrl.1 p h) (le_max_left _ _)
    · exact larger (ihr v₂ ctrl.2 p h) (le_max_right _ _)

end D19.Effective
