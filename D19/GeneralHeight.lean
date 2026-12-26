import D19.Biquadratic

/-! An arbitrary plane equation, including a point lying on conjugate
geometric components. Analytic coefficient bounds enter explicitly. -/
noncomputable section
namespace D19.Plane

theorem coefficient_cost {q B : ℝ} (hq : 1≤q) (h : 1≤B) :
    1+(q+1)*B ≤ (q+2)*B ∧ 1+q*((q+2)*B) ≤ (q+1)^2*B ∧
    (q+2)*B ≤ (q+1)^2*B := by
  refine ⟨by linarith,by linarith,?_⟩
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  nlinarith

theorem distance_cost {C B X Y p q z : ℝ} (hc : 0≤C) (hb : 0≤B)
    (hx : |X| ≤ C*B) (hy : |Y| ≤ C*B) (hp : |p| ≤ B) (hq : |q| ≤ B)
    (h : |z|^2 ≤ (|X|+|p|)^2+(|Y|+|q|)^2) :
    |z| ≤ 2*(C+1)*B := by
  have a := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (add_le_add hx hp) 2
  have b := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (add_le_add hy hq) 2
  have u : 0≤2*(C+1)*B := by positivity
  nlinarith [sq_nonneg (C*B+B)]

/-- A Sylvester matrix has at most 2N rows. The two logarithmic remainders
cost at most 2η and η. -/
theorem resultant_height {N : ℕ} {η logGrid logTwo t : ℝ}
    (e : t ≤ 2*N*η+2*N*logGrid+logTwo)
    (first : N*logGrid ≤ η) (second : logTwo ≤ η) :
    t ≤ (2*N+3)*η := by linarith

theorem absorb {N d : ℕ} {η Δ : ℝ} (hn : 1≤N) (hd : 1≤d)
    (he : 0≤η) (hp : 0≤Δ) : (2*N+3)*η ≤ majorant N d η Δ := by
  have hn' : 1≤(N:ℝ) := by exact_mod_cast hn
  have hd' : 1≤(d:ℝ) := by exact_mod_cast hd
  let a := 15*(N:ℝ)*d
  have base : 2*(N:ℝ)+3 ≤ a := by unfold a; nlinarith
  have ha : 1≤a := by linarith
  have ha0 : 0≤a := by linarith
  have powerBound : a ≤ a^(2*10^9*d) := by
    simpa only [pow_one] using pow_le_pow_right₀ ha (show 1≤2*10^9*d by omega)
  unfold majorant
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact mul_le_mul (base.trans powerBound) (by linarith) he (pow_nonneg ha0 _)

/-- Dichotomy at a point. The first disjunct uses a component defined
over K. The other uses a nonzero resultant with a distinct conjugate. -/
def specialized (eligible : Model → Prop) (N d : ℕ) (η disc t : ℝ) : Prop :=
  projection eligible N d η disc t ∨
    ∃ u v : ℝ, t ≤ 2*N*η+2*N*u+v ∧ (N:ℝ)*u ≤ η ∧ v ≤ η

theorem any_component {eligible : Model → Prop} {N d : ℕ} {η Δ t H c T : ℝ}
    (plane : EffectivePlane eligible) (hn : 1≤N) (hd : 1≤d)
    (he : 0≤η) (hp : 0≤Δ) (pr : specialized eligible N d η Δ t)
    (transfer : T ≤ t+H+c) : T ≤ majorant N d η Δ+H+c := by
  apply transfer.trans
  apply add_le_add_right
  apply add_le_add_right
  rcases pr with p | ⟨u,v,a,b,f⟩
  · exact coordinate_bound plane p
  · exact (resultant_height a b f).trans (absorb hn hd he hp)

theorem small_genus {n b g q : ℤ} (p : RH g 0 n b) (deg : n≤16)
    (pos : 0≤n) (hits : b≤8*q) (hq : q=1 ∨ q=2) :
    g ≤ 1+4*(8*q-4) ∧ g ≤ 49 := by
  unfold RH at p
  have n₁ := mul_le_mul_of_nonneg_left hits pos
  have n₂ := mul_le_mul_of_nonneg_right deg (show 0≤8*q-4 by omega)
  constructor <;> linarith [show q≤2 by omega]

theorem fibre_cardinality {P C : Type*} {S : Set P} {U : Set C} {n A : ℕ}
    (hn : 0<n) (hU : U.Finite) (bound : U.ncard ≤ A)
    (lift : P × Fin n → C) (hit : Set.MapsTo lift (S ×ˢ Set.univ) U)
    (inj : Set.InjOn lift (S ×ˢ Set.univ)) :
    S.Finite ∧ S.ncard ≤ A/n := by
  have fin := Set.Finite.of_injOn hit inj hU
  have h := (Set.ncard_le_ncard_of_injOn lift hit inj hU).trans bound
  rw [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at h
  refine ⟨(fin.image Prod.fst).subset ?_,(Nat.le_div_iff_mul_le hn).mpr h⟩
  intro p hp
  exact ⟨(p,⟨0,hn⟩),⟨hp,Set.mem_univ _⟩,rfl⟩

end D19.Plane
end
