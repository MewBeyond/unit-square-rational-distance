import D19.Differentials

/-! Kummer rank, reduced branch count and Riemann--Hurwitz.
RH is multiplied by two so it also represents the trivial cover. -/
namespace D19

def RH (g h n b : ℤ) : Prop := 4*(g-1) = n*(4*(h-1)+b)

theorem branch_test {g h n b : ℤ} (q : RH g h n b) (hn : 0 < n)
    (hh : 0 ≤ h) (hb : 0 ≤ b) :
    g ≤ 1 ↔ (h=0 ∧ b≤4) ∨ (h=1 ∧ b=0) := by
  unfold RH at q
  have aux : g ≤ 1 ↔ 4*(h-1)+b ≤ 0 := by
    constructor
    · intro hg
      by_contra! ht
      linarith [mul_pos hn ht]
    · intro ht
      linarith [mul_nonpos_of_nonneg_of_nonpos hn.le ht]
  omega

theorem graph_branch {r m f free both fixed : ℤ}
    (source : free+m=r+1) (joint : both+f=m) (paired : fixed=f) :
    2*free+both=2*(r+1)-m-fixed := by omega

theorem graph_threshold {g n m f : ℤ}
    (q : RH g 0 n (10-m-f)) (hn : 0<n) (hm : m ≤ 5) (hf : f≤m) :
    (g ≤ 1 ↔ 6 ≤ m+f) ∧ (g ≤ 1 → 3 ≤ m) := by
  have := branch_test q hn (by decide) (by omega)
  omega

theorem fibre_formula {r : ℕ} (hr : 4 ≤ r) :
    let z : ℤ := r
    let n := scale r
    RH (1+2*n*(z-2)) 0 (2^r) (2*z) ∧
    RH (1+n*(z-3)) 0 (2^(r-1)) (2*z-2) ∧
    RH (1+2*n*(z-1)) 0 (2^r) (2*z+2) ∧
    RH (1+n*(z-2)) 0 (2^(r-1)) (2*z) ∧
    RH (1+n*(z-3)) 0 (2^r) (z+1) ∧
    RH (1+2^(r-3)*(z-4)) 0 (2^(r-1)) z := by
  have p : (2:ℤ)^r=4*scale r := by
    unfold scale; conv_lhs => rw [show r=2+(r-2) by omega,pow_add]
    ring
  have q : (2:ℤ)^(r-1)=2*scale r := by
    unfold scale; rw [show r-1=1+(r-2) by omega,pow_add]; ring
  have s : scale r=2*2^(r-3) := by
    unfold scale; rw [show r-2=1+(r-3) by omega,pow_add]; ring
  dsimp only [RH]
  rw [p,q,s]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem genus_unique {n b h g g' : ℤ} (a : RH g h n b) (c : RH g' h n b) :
    g=g' := by unfold RH at *; omega

theorem square_fibres :
    RH 17 0 16 8 ∧ RH 5 0 8 6 ∧ RH 25 0 16 10 ∧
    RH 9 0 8 8 ∧ RH 5 0 16 5 ∧ RH 1 0 8 4 := by
  unfold RH; decide

theorem square_components :
    RH 0 0 2 2 ∧ RH 1 0 4 4 ∧ RH 1 0 8 4 ∧
    3*8=24 ∧ (4+2+4)*4 + 8*2 = 56 ∧ 24+32+8=64 ∧ 56+8+2=66 := by
  unfold RH; decide

/-- Odd simultaneous hits are forced by all square roots on the normalized lift.
If either factor has order one, the other factor has odd order. -/
theorem parity_contact (a b z : ℤ) (hs : 2*z=a+b) (ha : a=1) :
    ∃ m : ℤ, b=2*m+1 := by exact ⟨z-1,by omega⟩

/-- A graph of degree n can have only n <= 5 if a lift is low:
the five target fibres have at least n+4 odd entries, of which at most
five can meet the source marks. -/
theorem graph_degree_cap (n oddHits hits fixedCount b : ℤ)
    (rh : 5*n-2*(2*n-2) ≤ oddHits)
    (reduced : b=5+oddHits-hits-fixedCount)
    (hm : hits≤5) (hf : fixedCount≤hits) (low : b≤4) : n≤5 := by omega

end D19
