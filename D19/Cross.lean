import D19.Many

/-! A sharp example. Integer recurrences produce infinitely many
rational-distance points on each of two axes, without a rank oracle. -/
namespace D19.Cross

def den (n : ℕ) (w : ℤ) := 2^(n+3)*w

structure Seed (n : ℕ) where
  p : ℤ
  u : ℤ
  v : ℤ
  w : ℤ
  hp : Odd p
  hu : Odd u
  hv : Odd v
  hw : Odd w
  eq5 : u^2 = p^2+25*(den n w)^2
  eq9 : v^2 = p^2+81*(den n w)^2

def initial : Seed 0 where
  p := 2079
  u := 3329
  v := 5121
  w := 65
  hp := ⟨1039,by decide⟩
  hu := ⟨1664,by decide⟩
  hv := ⟨2560,by decide⟩
  hw := ⟨32,by decide⟩
  eq5 := by decide
  eq9 := by decide

theorem quartics {p u v q : ℤ} (e : u^2=p^2+25*q^2) (f : v^2=p^2+81*q^2) :
    (p^4+50*p^2*q^2+2025*q^4)^2 =
      (p^4-2025*q^4)^2+25*(2*p*u*v*q)^2 ∧
    (p^4+162*p^2*q^2+2025*q^4)^2 =
      (p^4-2025*q^4)^2+81*(2*p*u*v*q)^2 := by
  have h : (2*p*u*v*q)^2=4*p^2*(p^2+25*q^2)*(p^2+81*q^2)*q^2 := by
    rw [← e,← f]
    ring
  rw [h]
  constructor <;> ring

def next {n : ℕ} (z : Seed n) : Seed (n+1) := by
  let q := den n z.w
  have even : Even q := by
    exact (even_two.pow_of_ne_zero (by omega : n+3 ≠ 0)).mul_right _
  have h₂ : Even (q^2) := even.pow_of_ne_zero (by decide)
  have h₄ : Even (2025*q^4) := (even.pow_of_ne_zero (by decide : 4≠(0:ℕ))).mul_left _
  have eq : den (n+1) (z.p*z.u*z.v*z.w)=2*z.p*z.u*z.v*q := by
    unfold q den
    rw [show n+1+3=n+3+1 by omega,pow_succ]
    ring
  refine ⟨z.p^4-2025*q^4,z.p^4+50*z.p^2*q^2+2025*q^4,
    z.p^4+162*z.p^2*q^2+2025*q^4,z.p*z.u*z.v*z.w,z.hp.pow.sub_even h₄,
    (z.hp.pow.add_even (h₂.mul_left _)).add_even h₄,
    (z.hp.pow.add_even (h₂.mul_left _)).add_even h₄,
    ((z.hp.mul z.hu).mul z.hv).mul z.hw,?_,?_⟩
  · rw [eq]
    exact (quartics z.eq5 z.eq9).1
  · rw [eq]
    exact (quartics z.eq5 z.eq9).2

def orbit : (n : ℕ) → Seed n
  | 0 => initial
  | n+1 => next (orbit n)

def coord {n : ℕ} (z : Seed n) : ℚ := (z.p:ℚ)/den n z.w

theorem den_ne {n : ℕ} (z : Seed n) : (den n z.w : ℚ) ≠ 0 := by
  have h : z.w ≠ 0 := by obtain ⟨_,h⟩ := z.hw; omega
  have k : den n z.w ≠ 0 := mul_ne_zero (by norm_num) h
  exact_mod_cast k

theorem different {n m : ℕ} (h : n<m) (z : Seed n) (y : Seed m) : coord z ≠ coord y := by
  intro eq
  unfold coord at eq
  rw [div_eq_div_iff (den_ne z) (den_ne y)] at eq
  have a : z.p*den m y.w=y.p*den n z.w := by exact_mod_cast eq
  have b : 2^(n+3)*(2*(2^(m-(n+1))*z.p*y.w))=2^(n+3)*(y.p*z.w) := by
    unfold den at a
    rw [show m+3=n+3+(m-(n+1))+1 by omega,pow_succ,pow_add] at a
    linear_combination a
  have c := mul_left_cancel₀ (by norm_num : (2:ℤ)^(n+3)≠0) b
  obtain ⟨_,ho⟩ := y.hp.mul z.hw
  omega

theorem injective : Function.Injective (fun n => coord (orbit n)) := by
  intro n m e
  rcases lt_trichotomy n m with h|h|h
  · exact (different h _ _ e).elim
  · exact h
  · exact (different h _ _ e.symm).elim

def solutions : Set ℚ :=
  {t | ∃ u v : ℚ, u^2=t^2+25 ∧ v^2=t^2+81}

theorem on_axes {n : ℕ} (z : Seed n) : coord z ∈ solutions := by
  let q : ℚ := den n z.w
  have nz : q ≠ 0 := den_ne z
  refine ⟨(z.u:ℚ)/q,(z.v:ℚ)/q,?_⟩
  change ((z.u:ℚ)/q)^2 = ((z.p:ℚ)/q)^2+25 ∧ ((z.v:ℚ)/q)^2 = ((z.p:ℚ)/q)^2+81
  constructor
  · field_simp
    rw [mul_comm (q^2)]
    dsimp only [q]
    exact_mod_cast z.eq5
  · field_simp
    rw [mul_comm (q^2)]
    dsimp only [q]
    exact_mod_cast z.eq9

theorem infinite : solutions.Infinite := by
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective injective)
  rintro _ ⟨n,rfl⟩
  exact on_axes _

end D19.Cross
