import D19.Quartic

/-! The height loss is at most twice the discriminant. -/
namespace D19.Rational

theorem coprime_diff {r s δ : ℕ} (co : r.Coprime s) (rel : δ+s^4=r^4) :
    δ.Coprime (r*s) := by
  apply Nat.Coprime.mul_right
  · let g := δ.gcd r
    have gr : g ∣ r := Nat.gcd_dvd_right _ _
    have gd : g ∣ δ := Nat.gcd_dvd_left _ _
    have cop : g.Coprime (s^4) := Nat.Coprime.coprime_dvd_left gr (co.pow_right 4)
    have div : g ∣ s^4 := (Nat.dvd_add_iff_right gd).mpr (by
      rw [rel]
      exact dvd_pow gr (by decide : 4≠0))
    exact Nat.dvd_one.mp (cop.dvd_of_dvd_mul_left (by simpa using div))
  · let g := δ.gcd s
    have gs : g ∣ s := Nat.gcd_dvd_right _ _
    have gd : g ∣ δ := Nat.gcd_dvd_left _ _
    have cop : g.Coprime (r^4) := Nat.Coprime.coprime_dvd_left gs (co.symm.pow_right 4)
    have div : g ∣ r^4 := by
      rw [← rel]; exact dvd_add gd (dvd_pow gs (by decide : 4≠0))
    exact Nat.dvd_one.mp (cop.dvd_of_dvd_mul_left (by simpa using div))

/-- Cancellation in 2*p*r*s*v = δ*q, using the quartic relation. -/
theorem cancel_height {δ a b p q r s v : ℕ} (hc : Cases a b) (co : r.Coprime s)
    (diff : δ+s^4=r^4) (eq : v^2=r^4+a*r^2*s^2+s^4)
    (dbl : 2*p*r*s*v=δ*q) : δ ∣ 2*b*p := by
  apply ((coprime_diff co diff).pow_right 5).dvd_of_dvd_mul_right
  have hdisc : (a:ℤ)^2-4=b := by exact_mod_cast (pair_arith hc).2.2.2.1
  have he : (v:ℤ)^2=(r:ℤ)^4+a*(r:ℤ)^2*s^2+(s:ℤ)^4 := by exact_mod_cast eq
  have hd : (δ:ℤ)+(s:ℤ)^4=(r:ℤ)^4 := by exact_mod_cast diff
  have hp : (2:ℤ)*p*r*s*v=(δ:ℤ)*q := by exact_mod_cast dbl
  have alg : (b:ℤ)*(r:ℤ)^4*s^4 =
      (v:ℤ)^2*((v:ℤ)^2-2*(r:ℤ)^4-2*(s:ℤ)^4)+(δ:ℤ)^2 := by
    linear_combination -(r:ℤ)^4*s^4*hdisc -
      ((v:ℤ)^2-(s:ℤ)^4-(r:ℤ)^4+a*(r:ℤ)^2*s^2)*he -
      ((δ:ℤ)+(r:ℤ)^4-(s:ℤ)^4)*hd
  apply Int.natCast_dvd_natCast.mp
  push_cast
  refine ⟨(q:ℤ)*v*((v:ℤ)^2-2*(r:ℤ)^4-2*(s:ℤ)^4)+2*(p:ℤ)*r*s*δ,?_⟩
  linear_combination 2*(p:ℤ)*r*s*alg + (v:ℤ)*((v:ℤ)^2-2*(r:ℤ)^4-2*(s:ℤ)^4)*hp

theorem height_lower {r s : ℕ} (sr : s<r) :
    ∃ δ : ℕ, δ+s^4=r^4 ∧ r^3≤δ := by
  have e : s*s^3 ≤ s*r^3 := Nat.mul_le_mul_left s (Nat.pow_le_pow_left sr.le 3)
  have f := Nat.mul_le_mul_right (r^3) sr
  have ht : r^3+s^4 ≤ r^4 := by nlinarith only [e,f]
  exact ⟨r^4-s^4,by omega,by omega⟩

theorem clear_step {a p q r s : ℕ} {t z u : ℚ} (hs : 0<s)
    (frac : z*s=r) (init : t*q=p) (eq : Quartic a z u) (hu : 0<u)
    (step : 2*t*z*u=z^4-1) :
    ∃ v : ℕ, v^2=r^4+a*r^2*s^2+s^4 ∧ 2*p*r*s*v+s^4*q=r^4*q := by
  let V := u*(s:ℚ)^2
  have hv : 0<V := by unfold V; positivity
  have raw : V^2=(r:ℚ)^4+a*(r:ℚ)^2*s^2+(s:ℚ)^4 := by
    unfold Quartic at eq
    unfold V
    rw [mul_pow,eq,← frac]
    ring
  have hv₀ := integral_root (z:=V) (b:=(r:ℤ)^4+a*(r:ℤ)^2*s^2+(s:ℤ)^4) (by push_cast; exact raw)
  let v := V.num.natAbs
  have vv : (v:ℚ)=V := by
    unfold v
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hv).le, hv₀]
  rw [← vv] at raw
  refine ⟨v,by exact_mod_cast raw,?_⟩
  have e : (2:ℚ)*p*r*s*v+(s:ℚ)^4*q=(r:ℚ)^4*q := by
    rw [vv,← frac,← init]
    unfold V
    linear_combination (s:ℚ)^4*q*step
  exact_mod_cast e

def Witness (a M : ℕ) : Prop :=
  ∃ (p q : ℕ) (w u : ℚ), 0<p ∧ 0<q ∧ p≤M ∧ q≤M ∧
    0<w ∧ 0<u ∧ w*q=p ∧ Quartic a w u

theorem invert_frac {t w : ℚ} {p q M : ℕ}
    (ht : t=w ∨ t=1/w) (hw : 0<w) (p0 : 0<p) (q0 : 0<q)
    (pm : p≤M) (qm : q≤M) (frac : w*q=p) :
    ∃ i j : ℕ, 0<i ∧ 0<j ∧ i≤M ∧ j≤M ∧ t*j=i := by
  rcases ht with rfl|rfl
  · exact ⟨p,q,p0,q0,pm,qm,frac⟩
  · refine ⟨q,p,q0,p0,qm,pm,?_⟩
    rw [← frac]; field_simp

theorem small_ceiling {r b p : ℕ} (hr : 0<r) (hb : b≤32)
    (hp : p≤r) (h : r^3≤2*b*p) : r≤8 := by
  have t : 2*b*p≤64*r := Nat.mul_le_mul (by omega) hp
  have lt : r^2 ≤ 64 := by
    apply Nat.le_of_mul_le_mul_right _ hr
    rw [← pow_succ]
    exact h.trans t
  nlinarith

theorem minimal_small {a b M : ℕ} (hc : Cases a b) (witness : Witness a M)
    (minimal : ∀ n, Witness a n → M≤n) :
    ∃ r s v : ℕ, 0<s ∧ s<r ∧ r≤8 ∧ v^2=r^4+a*r^2*s^2+s^4 := by
  obtain ⟨p,q,w,u,hp,hq,pm,qm,hw,hu,frac,eq⟩ := witness
  obtain ⟨t,z,y,ht,hz,hy,qu,dbl⟩ := positive_step hc hw hu eq
  obtain ⟨i,j,hi,_,im,_,fr⟩ := invert_frac ht hw hp hq pm qm frac
  have h₀ : 0<z := by linarith
  obtain ⟨r,s,hr,hs,co,fz⟩ := fraction h₀
  have sr : s<r := by
    have h : (s:ℚ)<r := by
      rw [← fz]
      exact lt_mul_of_one_lt_left (by positivity) hz
    exact_mod_cast h
  have mr := minimal r ⟨r,s,z,y,hr,hs,le_rfl,sr.le,h₀,hy,fz,qu⟩
  obtain ⟨δ,hδ,lo⟩ := height_lower sr
  obtain ⟨v,hv,rel⟩ := clear_step hs fz fr qu hy dbl
  have dt : 2*i*r*s*v=δ*j := by rw [← hδ,add_mul] at rel; omega
  have bd := Nat.le_of_dvd (show 0<2*b*i from
    Nat.mul_pos (Nat.mul_pos (by decide) (pair_arith hc).1) hi)
    (cancel_height hc co hδ hv dt)
  exact ⟨r,s,v,hs,sr,small_ceiling hr (pair_arith hc).2.1 (im.trans mr) (lo.trans bd),hv⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 9000 in
/-- Kernel evaluation tests both quartics at every 0 < s < r ≤ 8. -/
theorem no_small :
    ∀ a : Fin 7, a.val=3 ∨ a.val=6 → ∀ r s : Fin 9, 0<s.val → s.val<r.val →
      ∀ v : Fin 182, v.val^2 ≠ r.val^4+a.val*r.val^2*s.val^2+s.val^4 := by decide

theorem no_quartic {a b : ℕ} (hc : Cases a b) {w u : ℚ} (hw : 0<w) (hu : 0<u)
    (eq : Quartic a w u) : False := by
  classical
  obtain ⟨p,q,hp,hq,_,fq⟩ := fraction hw
  have h : ∃ M, Witness a M :=
    ⟨max p q,p,q,w,u,hp,hq,le_max_left _ _,le_max_right _ _,hw,hu,fq,eq⟩
  obtain ⟨r,s,v,hs,sr,small,hv⟩ := minimal_small hc (Nat.find_spec h) (fun _ => Nat.find_min' h)
  have ha : a=3 ∨ a=6 := by rcases hc with h|h <;> omega
  have sm : s≤8 := by omega
  have bd : v^2≤8^4+6*8^2*8^2+8^4 := by
    rw [hv]
    exact Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left small 4)
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left small 2))
        (Nat.pow_le_pow_left sm 2))) (Nat.pow_le_pow_left sm 4)
  have lt : v<182 := by nlinarith
  exact no_small ⟨a,by omega⟩ ha ⟨r,by omega⟩ ⟨s,by omega⟩ hs sr ⟨v,lt⟩ hv

end D19.Rational
