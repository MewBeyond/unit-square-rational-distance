import D19.Pencil
import Mathlib.Data.Int.ModEq

/-! Elementary certificate for absence of rational roots. The list stores
coefficients in descending order. Reduction checks all primitive pairs
modulo a small integer, so no assumption of primality is needed. -/
namespace D19.NoRoot

def value {R : Type*} [CommRing R] (x y : R) : List ℤ → R
  | [] => 0
  | a::t => a*x^t.length+y*value x y t

theorem rescale (x y : ℚ) (v : List ℤ) :
    y*value (x*y) y v=y^v.length*value x 1 v := by
  induction v with
  | nil => simp [value]
  | cons a t ih =>
    simp only [value,List.length_cons,pow_succ,mul_pow,one_mul]
    linear_combination y*ih

theorem cast_value (x y : ℤ) (v : List ℤ) :
    ((value x y v : ℤ):ℚ)=value (x:ℚ) (y:ℚ) v := by
  induction v with
  | nil => simp [value]
  | cons a t ih =>
    simp only [value]
    push_cast
    rw [ih]

theorem congr {a b c d m : ℤ} (h : a ≡ b [ZMOD m]) (e : c ≡ d [ZMOD m])
    (v : List ℤ) : value a c v ≡ value b d v [ZMOD m] := by
  induction v with
  | nil => exact Int.ModEq.refl 0
  | cons x t ih => exact ((h.pow t.length).mul_left x).add (e.mul ih)

abbrev Witness := ℕ × List ℤ
def valid (w : Witness) :=
  2≤w.1 && (List.range w.1).all fun i => (List.range w.1).all fun j =>
    (i==0 && j==0) || value (i:ℤ) (j:ℤ) w.2 % w.1 != 0

theorem residue {m : ℕ} (h : 2≤m) (x : ℤ) :
    ∃ i ∈ List.range m, (i:ℤ)=x%m := by
  have nz : (m:ℤ)≠0 := by omega
  have hn := Int.emod_nonneg x nz
  have hu := Int.emod_lt x nz
  refine ⟨(x%m).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem no_root (w : Witness) (hv : valid w=true) (z : ℚ) : value z 1 w.2≠0 := by
  intro h
  obtain ⟨m,v⟩ := w
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
  have den : (z.den:ℚ)≠0 := by exact_mod_cast z.den_ne_zero
  have e : (z.num:ℚ)=z*z.den := (div_eq_iff den).mp z.num_div_den
  have r : value z.num (z.den:ℤ) v=0 := by
    have hr : ((value z.num (z.den:ℤ) v:ℤ):ℚ)=0 := by
      rw [cast_value,e,Int.cast_natCast]
      apply mul_left_cancel₀ den
      rw [rescale]
      change value z 1 v=0 at h
      rw [h,mul_zero,mul_zero]
    exact_mod_cast hr
  obtain ⟨i,hi,ei⟩ := residue hv.1 z.num
  obtain ⟨j,hj,ej⟩ := residue hv.1 z.den
  have f : (i:ℤ) ≡ z.num [ZMOD (m:ℤ)] := by rw [ei]; exact Int.emod_emod _ _
  have g : (j:ℤ) ≡ (z.den:ℤ) [ZMOD (m:ℤ)] := by rw [ej]; exact Int.emod_emod _ _
  have u : value (i:ℤ) (j:ℤ) v%(m:ℤ)=0 := by
    have t := congr f g v
    rw [r] at t
    simpa only [Int.ModEq,Int.zero_emod] using t
  have m0 := hv.1
  have s := hv.2 i hi j hj
  simp [u] at s
  have a : m ∣ z.num.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero (by omega))
  have b : m ∣ z.den := Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero (by omega))
  have c := Nat.dvd_gcd a b
  rw [z.reduced] at c
  have := Nat.eq_one_of_dvd_one c
  omega

end D19.NoRoot
