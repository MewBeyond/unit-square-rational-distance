import D19.Base

/-! Signed distances in vertex order 00, 10, 01, 11. -/
namespace D19
variable {k : Type*} [Field k]

def raw (x y a b c d t : k) : Prop :=
  a^2 = x^2 + y^2 ∧ b^2 = (x-t)^2 + y^2 ∧
  c^2 = x^2 + (y-t)^2 ∧ d^2 = (x-t)^2 + (y-t)^2

def normCoord (a b t : k) := a^2 - b^2 + t^2

def eliminated (a b c d t : k) : Prop :=
  a^2-b^2-c^2+d^2 = 0 ∧
  normCoord a b t ^ 2 + normCoord a c t ^ 2 = 4*t^2*a^2

theorem distance_differences {x y a b c d t : k} (p : raw x y a b c d t) :
    2*t*x = normCoord a b t ∧ 2*t*y = normCoord a c t ∧ a^2-b^2-c^2+d^2 = 0 := by
  obtain ⟨ha,hb,hc,hd⟩ := p
  unfold normCoord
  rw [ha,hb,hc,hd]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem raw_to_eliminated {x y a b c d t : k} (p : raw x y a b c d t) :
    eliminated a b c d t := by
  obtain ⟨hx,hy,hg⟩ := distance_differences p
  refine ⟨hg,?_⟩
  rw [← hx, ← hy, p.1]
  ring

theorem reconstruct [CharZero k] {x y a b c d t : k} (ht : t ≠ 0) :
    raw x y a b c d t ↔
    eliminated a b c d t ∧ 2*t*x = normCoord a b t ∧ 2*t*y = normCoord a c t := by
  constructor
  · intro p
    exact ⟨raw_to_eliminated p, (distance_differences p).1, (distance_differences p).2.1⟩
  rintro ⟨⟨q,f⟩,hx,hy⟩
  rw [← hx,← hy] at f
  have ha : a^2 = x^2 + y^2 := by
    apply mul_left_cancel₀ (show 4*t^2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero 2 ht))
    linear_combination -f
  unfold normCoord at hx hy
  refine ⟨ha,?_,?_,?_⟩
  · linear_combination ha + hx
  · linear_combination ha + hy
  · linear_combination ha + hx + hy + q

theorem inverse_map [CharZero k] {a b c d t : k} (ht : t ≠ 0) (p : eliminated a b c d t) :
    raw (normCoord a b t / (2*t)) (normCoord a c t / (2*t)) a b c d t := by
  rw [reconstruct ht]
  exact ⟨p,mul_div_cancel₀ _ (mul_ne_zero twice_ne_zero ht),mul_div_cancel₀ _ (mul_ne_zero twice_ne_zero ht)⟩

theorem cartesian_split {i : k} (hi : i^2 = -1) (x y p q : k) :
    (x+i*y-(p+i*q))*(x-i*y-(p-i*q)) = (x-p)^2+(y-q)^2 := by
  linear_combination -(y-q)^2 * hi

theorem rational_recovery {x y a b c d : ℝ} (p : raw x y a b c d 1)
    (u v w : ℚ) (hu : a=u) (hv : b=v) (hw : c=w) :
    x = (↑((u^2-v^2+1)/2 : ℚ) : ℝ) ∧ y = (↑((u^2-w^2+1)/2 : ℚ) : ℝ) := by
  obtain ⟨h₁,h₂,_⟩ := distance_differences p
  unfold normCoord at h₁ h₂
  rw [hu,hv] at h₁
  rw [hu,hw] at h₂
  push_cast
  constructor <;> linarith

structure Point (K : Type*) where
  x : K
  y : K
  a : K
  b : K
  c : K
  d : K
  t : K

namespace Point
def onX (p : Point k) := raw p.x p.y p.a p.b p.c p.d p.t
def R (p : Point k) : Point k := ⟨p.t-p.y,p.x,p.c,p.a,p.d,p.b,p.t⟩
def S (p : Point k) : Point k := ⟨p.y,p.x,p.a,p.c,p.b,p.d,p.t⟩
def deck (u v w z : k) (p : Point k) : Point k :=
  ⟨p.x,p.y,u*p.a,v*p.b,w*p.c,z*p.d,p.t⟩

theorem rot {p : Point k} (h : p.onX) : p.R.onX := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  change raw (p.t-p.y) p.x p.c p.a p.d p.b p.t
  unfold raw
  rw [h₀,h₁,h₂,h₃]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem refl {p : Point k} (h : p.onX) : p.S.onX := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  change raw p.y p.x p.a p.c p.b p.d p.t
  unfold raw
  rw [h₀,h₁,h₂,h₃]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem sign_change {p : Point k} (h : p.onX) {u v w z : k}
    (hu : u^2=1) (hv : v^2=1) (hw : w^2=1) (hz : z^2=1) :
    (p.deck u v w z).onX := by
  simpa only [onX,deck,raw,mul_pow,hu,hv,hw,hz,one_mul] using h

theorem dihedral (p : Point k) :
    p.R.R.R.R = p ∧ p.S.S = p ∧ p.S.R.S = p.R.R.R := by
  cases p
  simp [R,S]

theorem sign_product (p : Point k) (u v w z i j l m : k) :
    (p.deck u v w z).deck i j l m = p.deck (i*u) (j*v) (l*w) (m*z) := by
  simp [deck,mul_assoc]

theorem permute_signs (p : Point k) (u v w z : k) :
    (p.deck u v w z).R = p.R.deck w u z v ∧ (p.deck u v w z).S = p.S.deck u w v z :=
  ⟨rfl,rfl⟩

end Point
end D19
