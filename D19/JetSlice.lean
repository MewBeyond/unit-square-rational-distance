import D19.JetLength

/-! Counting the components selected by a generic projection fibre.
The geometric inequalities are stated at the level of scheme lengths. -/

namespace D19.Jet
open Finset Boxes

def numer (i : ℕ) := 5^(82-i)
def denom (i : ℕ) := 12500000*6^(82-i)

def cap (i : ℕ) := 81*(i+1)^2*denom i^(i+1)/numer i^(i+1)
def ways (i : ℕ) := Nat.factorial 82 / (i.factorial * (82-i).factorial)
def single : ℕ := ∑ i : Fin 83, ways i * cap i
def cutDegree : ℕ := 10^597

theorem choices (i : Fin 83) : ways i = Nat.choose 82 i :=
  (Nat.choose_eq_factorial_div_factorial (show i.val ≤ 82 by omega)).symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem two_slices : 2*single+80 ≤ 32*cutDegree := by decide +kernel

/-- For one choice of the c = i + 1 normal coordinates including the base.
The positive slot indices j are sorted and extended strictly increasingly.
The weights w include the unit base weight. -/
structure Cluster (t i : ℕ) where
  components : ℕ
  length : ℕ
  w : Fin (i+1) → ℕ
  pos : ∀ a, 0 < w a
  j : ℕ → ℕ
  increasing : StrictMono j
  first : 0 < j 0
  normal : components * (indices w (t*numer i/denom i)).card ≤ length
  bezout : length * (∏ a, w a) * (∏ a ∈ range i, j a) ≤ 81*(i+1)*t^(i+1)

theorem cluster_bound {t i : ℕ} (ht : 0 < t) (C : Cluster t i) : C.components ≤ cap i := by
  have n := weighted_rational C.pos (t*numer i) (show 0 < denom i by unfold denom; positivity)
  rw [Fintype.card_fin,Nat.factorial_succ] at n
  have b := le_trans (Nat.mul_le_mul_left _ (slots_product C.j C.increasing C.first i)) C.bezout
  have e := Nat.mul_le_mul_right (∏ a, C.w a) C.normal
  have f := le_trans (Nat.mul_le_mul_right i.factorial e) b
  have p : 0 < numer i := by unfold numer; positivity
  rw [cap,Nat.le_div_iff_mul_le (by positivity)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t^(i+1) by positivity)
  calc
    _ = C.components * (t*numer i)^(i+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ n
    _ = C.components * (indices C.w (t*numer i/denom i)).card *
        (∏ a, C.w a) * i.factorial * ((i+1)*denom i^(i+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ f
    _ = _ := by ring

structure Slice (t : ℕ) where
  rows : (i : Fin 83) → Fin (Nat.choose 82 i) → Cluster t i

def Slice.size {t : ℕ} (S : Slice t) :=
  ∑ i : Fin 83, ∑ J, (S.rows i J).components

theorem slice_bound {t : ℕ} (ht : 0 < t) (S : Slice t) : S.size ≤ single := by
  apply sum_le_sum
  intro i _
  apply le_trans (sum_le_sum (fun J _ => cluster_bound ht (S.rows i J)))
  rw [sum_const,card_univ,Fintype.card_fin,choices,nsmul_eq_mul,Nat.cast_id]

end D19.Jet
