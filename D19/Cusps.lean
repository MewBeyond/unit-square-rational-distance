import D19.JetCollection
import Mathlib.Data.Nat.Prime.Basic

/-! The projective-line quotient of the cusp permutation action.
We use a field as the finite chart, and none for infinity. -/

namespace D19.Cusps
open Finset

theorem lower_left {a b c c' : ℕ} (cop : Nat.Coprime a b) (entry : c*b=c'*a) :
    a ∣ c := cop.dvd_of_dvd_mul_right (by rw [entry]; exact dvd_mul_left a c')

/-- Assigned to an index n subgroup fixing infinity under reduction.
The first cycle has length b. The four sets are the fixed cosets of
elliptic generators. The point shifts allow for conjugation. -/
structure Cover (n b p : ℕ) where
  K : Type
  [field : Field K]
  [finite : Fintype K]
  size : Fintype.card K = p
  colour : Fin n → Option K
  trans : ∀ x : Option K, ∃ σ : Equiv.Perm (Fin n), ∀ i, colour i=none ↔ colour (σ i)=x
  home : Finset (Fin n)
  width : home.card=b
  atHome : ∀ i ∈ home, colour i=none
  cusp : Equiv.Perm (Fin n)
  preserve : ∀ i, colour (cusp i)=none ↔ colour i=none
  other : ∀ i ∉ home, ∀ j ∉ home, ∃ t : ℕ, cusp^[t] i=j
  fixed : Fin 4 → Finset (Fin n)
  count : (∑ j, (fixed j).card) = 2*n
  shift : Fin 4 → K
  equation : ∀ j, ∀ i ∈ fixed j, ∃ x, colour i=some x ∧ 2*(x-shift j)^2+1=0

attribute [instance] Cover.field Cover.finite

variable {n b p : ℕ}

theorem infinity (V : Cover n b p) (hb : 0 < b) (i : Fin n) :
    V.colour i=none ↔ i ∈ V.home := by
  refine ⟨fun hz => ?_,V.atHome i⟩
  by_contra outside
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<V.home.card by rw [V.width]; exact hb)
  obtain ⟨σ,hσ⟩ := V.trans (some 0)
  have h := (hσ u).mp (V.atHome u hu)
  have bad : σ u ∉ V.home := by
    intro he
    have := V.atHome _ he
    simp [this] at h
  obtain ⟨t,ht⟩ := V.other _ outside _ bad
  have z (r : ℕ) : V.colour (V.cusp^[r] i)=none := by
    induction r with
    | zero => exact hz
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact (V.preserve _).mpr ih
  have w := z t
  rw [ht,h] at w
  contradiction

theorem each (V : Cover n b p) (hb : 0 < b) [DecidableEq V.K] (x : Option V.K) :
    #{i | V.colour i=x} = b := by
  refine Eq.trans ?_ V.width
  symm
  obtain ⟨σ,hσ⟩ := V.trans x
  apply card_bij (fun i _ => σ i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(hσ i).mp (V.atHome i hi)⟩
  · intro i _ j _ e
    exact σ.injective e
  · intro j hj
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact ⟨i,(infinity V hb i).mp ((hσ i).mpr (mem_filter.mp hj).2),rfl⟩

theorem degree (V : Cover n b p) (hb : 0 < b) : n=(p+1)*b := by
  classical
  have h := sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=V.colour)
    (fun _ _ => mem_univ _) (fun _ => (1:ℕ))
  simpa [each V hb,Fintype.card_option,V.size] using h.symm

theorem quadratic {K : Type} [Field K] {x y h : K}
    (hx : 2*(x-h)^2+1=0) (hy : 2*(y-h)^2+1=0) : x=y ∨ x=2*h-y := by
  have two : (2:K) ≠ 0 := by
    intro e
    simp [e] at hx
  have z : 2*((x-y)*(x-(2*h-y)))=0 := by linear_combination hx - hy
  simpa only [mul_eq_zero,sub_eq_zero] using (mul_eq_zero.mp z).resolve_left two

theorem visits_bound (V : Cover n b p) (hb : 0 < b) (j : Fin 4) :
    (V.fixed j).card ≤ 2*b := by
  classical
  by_cases h : (V.fixed j).Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨y,_,hy⟩ := V.equation j i hi
    have sub : V.fixed j ⊆ (univ.filter fun u => V.colour u=some y) ∪
        (univ.filter fun u => V.colour u=some (2*V.shift j-y)) := by
      intro u hu
      obtain ⟨x,c,hx⟩ := V.equation j u hu
      rcases quadratic hx hy with rfl|h'
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,c⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by rw [c,h']⟩)
    apply le_trans (card_le_card sub)
    exact le_trans (card_union_le _ _) (by rw [each V hb,each V hb,two_mul])
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

theorem width_four (V : Cover n b p) (hb : 0 < b) (hp : 3 ≤ p) :
    n=4*b := by
  have bnd := sum_le_sum (s:=univ) fun j _ => visits_bound V hb j
  rw [V.count,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at bnd
  have h : 4*b ≤ n := by
    rw [degree V hb]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- What the two analytic charts supply after the pole orders have
been arranged in decreasing order at a common cusp. -/
structure Data (n : ℕ) where
  a : ℕ
  b : ℕ
  pos : 0 < b
  order : b < a
  proper : a < n
  cop : Nat.Coprime a b
  rotation : 4 ∣ a+b
  forward : ∀ p, Nat.Prime p → 3 ≤ p → p ∣ a → Nonempty (Cover n b p)
  reverse : ∀ p, Nat.Prime p → 3 ≤ p → p ∣ b → Nonempty (Cover n a p)

theorem orders (D : Data n) : D.a=3 ∧ D.b=1 ∧ n=4 := by
  have ab := D.order
  have hb := D.pos
  have an := D.proper
  have four := D.rotation
  have odd : ¬2 ∣ D.a := by
    intro h
    have h' : 2 ∣ D.b := by omega
    have := Nat.dvd_gcd h h'
    rw [D.cop.gcd_eq_one] at this
    omega
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show D.a≠1 by omega)
  have ph : 3 ≤ p := by
    have := hp.two_le
    by_contra! l
    exact odd (by rwa [show p=2 by omega] at dp)
  obtain ⟨V⟩ := D.forward p hp ph dp
  have nf := width_four V hb ph
  have b1 : D.b=1 := by
    by_contra h
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd h
    have qh : 3 ≤ q := by
      have := hq.two_le
      by_contra! l
      rw [show q=2 by omega] at dq
      omega
    obtain ⟨W⟩ := D.reverse q hq qh dq
    have := width_four W (by omega) qh
    omega
  omega

end D19.Cusps
