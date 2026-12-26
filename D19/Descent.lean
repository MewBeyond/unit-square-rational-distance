import D19.DescentBound

/-! Arithmetic exclusion of the two gap systems, with no elliptic-curve input. -/
namespace D19.Rational

theorem no_positive_cubic {m : ℕ} (hm : m=1 ∨ m=2)
    {x y : ℚ} (h : cubic m x y) (hx : 0<x) : False := by
  obtain ⟨w,u,hw,hu,q⟩ := quartic_of_positive (m^2+2) (y:=y) hx (by
    push_cast
    unfold cubic at h
    linear_combination h)
  rcases hm with rfl|rfl
  · exact no_quartic (b:=5) (Or.inl ⟨rfl,rfl⟩) hw hu q
  · exact no_quartic (b:=32) (Or.inr ⟨rfl,rfl⟩) hw hu q

theorem no_gap {m : ℕ} (hm : m=1 ∨ m=2) {t w z : ℚ}
    (a : w^2=t^2+1) (b : z^2=(t-m)^2+1) : False := by
  have a' : |w|^2=t^2+1 := by rwa [sq_abs]
  have b' : (-|z|)^2=(t-m)^2+1 := by rwa [neg_sq,sq_abs]
  have pos : 0<t+|w| := by
    by_contra! he
    nlinarith [mul_nonpos_of_nonpos_of_nonneg he (abs_nonneg w),
      mul_nonpos_of_nonneg_of_nonpos (show 0≤ |w|-t by linarith [abs_nonneg w]) he]
  have neg : t-m+-|z|<0 := by
    by_contra! he
    nlinarith [mul_nonneg he (show 0≤t-m+|z| by linarith [abs_nonneg z])]
  obtain ⟨_,_,h,hx⟩ := gap_map a' b' pos neg
  exact no_positive_cubic hm h hx

theorem no_edge {t a b c d : ℚ} (p : raw t 0 a b c d 1) : False := by
  obtain ⟨_,_,hc,hd⟩ := p
  apply no_gap (Or.inl rfl) (t:=t) (w:=c) (z:=d) <;> norm_num at * <;> linarith

theorem no_midline {t a b c d : ℚ} (p : raw t (1/2) a b c d 1) : False := by
  obtain ⟨ha,hb,_⟩ := p
  apply no_gap (Or.inr rfl) (t:=2*t) (w:=2*a) (z:=2*b) <;> norm_num <;> linarith

end D19.Rational
