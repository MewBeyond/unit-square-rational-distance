import D19.Base
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Nine marked pairs already force a graph. The input counts odd
visits on one projection and the branches common to both projections
at the same label. -/
namespace D19.Many
open Finset

structure Visits where
  a : ℤ
  b : ℤ
  h : ℤ
  g : ℤ
  e : ℤ
  branch : ℤ
  same : Fin 9 → ℤ
  odd : Fin 9 → ℤ
  pos : 0<b
  ordered : b≤a
  genus : 0≤h
  cover : 0<e
  low : g≤1
  rh : 4*(g-1)=e*(4*h-4+branch)
  counts : ∀ i, 0 ≤ same i ∧ same i ≤ odd i ∧ odd i ≤ a ∧ (a-odd i)%2=0
  ramification : 9*a - (∑ i, odd i) ≤ 2*(2*a+2*h-2)
  unmatched : ∑ i, (odd i-same i) ≤ branch
  singular : ∑ i, same i*(same i-1) ≤ 2*(a-1)*(b-1)-2*h

variable (V : Visits)

theorem lower : 5*V.a ≤ ∑ i, V.same i := by
  have h : 4*V.h-4+V.branch ≤ 0 := by
    by_contra! hn
    linarith only [V.rh,V.low,mul_pos V.cover hn]
  have b := V.unmatched
  rw [sum_sub_distrib] at b
  linarith only [b,h,V.ramification]

theorem cauchy (c : Fin 9 → ℤ) :
    (∑ i, c i)^2 ≤ 9*((∑ i, c i*(c i-1)) + ∑ i, c i) := by
  let n := ∑ i, c i
  have q : 0 ≤ ∑ i, (9*c i-n)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have eq : ∑ i, (9*c i-n)^2 =
      ∑ i, (81*(c i*(c i-1))+81*c i-18*n*c i+n^2) := by
    apply sum_congr rfl
    intro i _
    ring
  rw [eq,sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at q
  unfold n at q
  push_cast at q
  linarith

theorem at_most_two : V.a ≤ 2 := by
  by_contra! ht
  have l := lower V
  have q := cauchy V.same
  have b := mul_le_mul_of_nonneg_left V.ordered (show 0≤V.a-1 by omega)
  have z := mul_nonneg (show 0≤(∑ i, V.same i)-5*V.a by linarith)
    (show 0≤(∑ i, V.same i)+5*V.a-9 by linarith)
  nlinarith only [ht,V.singular,V.genus,b,q,z,sq_nonneg (V.a-3)]

theorem graph : V.a=1 ∧ V.b=1 := by
  have u := at_most_two V
  have z := V.pos
  have o := V.ordered
  by_cases h : V.a=2
  · have localBound (i : Fin 9) : V.same i ≤
        V.same i*(V.same i-1) + (V.odd i-V.same i) := by
      obtain ⟨a,b,c,d⟩ := V.counts i
      have alternatives : V.same i=0 ∨ V.same i=1 ∨ V.same i=2 := by omega
      rcases alternatives with t|t|t <;> rw [t] <;> omega
    have sum := sum_le_sum (s:=univ) (fun i _ => localBound i)
    rw [sum_add_distrib] at sum
    have br : V.branch≤4 := by
      by_contra! hn
      have r := mul_pos V.cover (show 0 < 4*V.h-4+V.branch by have := V.genus; omega)
      linarith only [V.low,V.rh,r]
    have sg := V.singular
    have l := lower V
    rw [h] at sg l
    have := V.genus
    have := V.unmatched
    omega
  · omega

/-- The line or circle reflection has k nonempty nonfixed orbits in
the marked set. Each orbit contributes two branch points. -/
theorem graph_lifts {k g : ℕ} (rh : 4+2^k*(2*k) = 4*g+4*2^k) :
    (g≤1 ↔ k≤2) ∧ (k≤2 → g=if k=2 then 1 else 0) := by
  by_cases h : k≤2
  · have opts : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases opts with rfl|rfl|rfl <;> norm_num at * <;> omega
  · have h' : 2^k*4 < 2^k*(2*k) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    rw [mul_comm (2^k) 4] at h'
    omega

/-- If two qualifying graphs fail to cover the labels, there is just
one outside both. All four labels off either graph have to be paired. -/
theorem gap_case {s a b i gap : ℕ} (large : 9 ≤ s) (A : s≤a+4) (B : s≤b+4)
    (meet : i≤2) (unionCount : a+b+gap=s+i) (lost : 0<gap) :
    s=9 ∧ a=5 ∧ b=5 ∧ i=2 ∧ gap=1 := by omega

theorem no_third {s c x y : ℕ} (large : 9 ≤ s)
    (covered : c≤x+y) (m₁ : x≤2) (m₂ : y≤2) (C : s≤c+4) : False := by omega

theorem unique_large {s a b i gap : ℕ} (large : 11 ≤ s) (A : s≤a+4) (B : s≤b+4)
    (meet : i≤2) (unionCount : a+b+gap=s+i) : False := by omega

end D19.Many
