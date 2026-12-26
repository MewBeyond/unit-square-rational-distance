import D19.NoRoot

/-! A cubic over the Gaussian rationals cannot have ramification at
three finite square marks and infinity. In combination with the
harmonic case in BranchCubic this forces two full marked fibres. -/
namespace D19.Third
open BranchCubic (disc split)

def real4 (a b t : ℤ) :=
  a^4+2*a^3*t-6*a^2*b^2+24*a^2*b*t-6*a*b^2*t+72*a*b*t^2+b^4-8*b^3*t+54*b*t^3

def imag4 (a b t : ℤ) :=
  4*a^3*b-8*a^3*t+6*a^2*b*t-36*a^2*t^2-4*a*b^3+24*a*b^2*t-54*a*t^3-
    2*b^3*t+36*b^2*t^2-27*t^4

def residues := (List.range 11).all fun a => (List.range 11).all fun b =>
  (List.range 11).all fun t =>
    real4 a b t % 11 != 0 || imag4 a b t % 11 != 0 || (a==0 && b==0 && t==0)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem checked : residues=true := by decide +kernel

theorem modulo {a b t : ℤ} (x : real4 a b t=0) (y : imag4 a b t=0) :
    11 ∣ a ∧ 11 ∣ b ∧ 11 ∣ t := by
  obtain ⟨u,hu,eu⟩ := NoRoot.residue (by decide : 2≤11) a
  obtain ⟨v,hv,ev⟩ := NoRoot.residue (by decide : 2≤11) b
  obtain ⟨w,hw,ew⟩ := NoRoot.residue (by decide : 2≤11) t
  have f : (u:ℤ) ≡ a [ZMOD 11] := by rw [eu]; exact Int.mod_modEq _ _
  have g : (v:ℤ) ≡ b [ZMOD 11] := by rw [ev]; exact Int.mod_modEq _ _
  have h : (w:ℤ) ≡ t [ZMOD 11] := by rw [ew]; exact Int.mod_modEq _ _
  have r : real4 u v w ≡ real4 a b t [ZMOD 11] := by unfold real4; gcongr
  have i : imag4 u v w ≡ imag4 a b t [ZMOD 11] := by unfold imag4; gcongr
  rw [x] at r
  rw [y] at i
  have c := checked
  simp only [residues,List.all_eq_true] at c
  have z := c u hu v hv w hw
  have r0 : real4 u v w % 11=0 := by simpa [Int.ModEq] using r
  have i0 : imag4 u v w % 11=0 := by simpa [Int.ModEq] using i
  simp [r0,i0] at z
  norm_num at eu ev ew
  omega

theorem descent (n : ℕ) {a b t : ℤ} (pos : 0<t) (ht : t.natAbs=n)
    (h : real4 a b t=0) (j : imag4 a b t=0) : False := by
  induction n using Nat.strong_induction_on generalizing a b t with
  | h n ih =>
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩ := modulo h j
    apply ih w.natAbs (by omega) (a:=u) (b:=v) (t:=w) (by omega) rfl
    · apply mul_left_cancel₀ (by decide : (14641:ℤ)≠0)
      unfold real4 at *
      linear_combination h
    · apply mul_left_cancel₀ (by decide : (14641:ℤ)≠0)
      unfold imag4 at *
      linear_combination j

variable {K : Type*} [Field K] [CharZero K]

def right (i c : K) := c^4+(2-8*i)*c^3-36*i*c^2-54*i*c-27*i

set_option maxHeartbeats 1200000 in
theorem obstruction {i : K} (hi : i^2= -1) (x y : ℚ)
    (h : right i ((x:K)+i*y)=0) : False := by
  obtain ⟨n,a,b,hn,ha,hb,_⟩ := Rational.primitive_pair x y
  let t : ℤ := n
  have pos : 0<t := by unfold t; omega
  have hx : (t:K)*(x:K)=(a:K) := by unfold t; exact_mod_cast ha
  have hy : (t:K)*(y:K)=(b:K) := by unfold t; exact_mod_cast hb
  let w : K := (a:K)+i*b
  have ew : w=(t:K)*(x+i*(y:K)) := by unfold w; rw [← hx,← hy]; ring
  have cleared : w^4+(2-8*i)*w^3*t-36*i*w^2*(t:K)^2-
      54*i*w*(t:K)^3-27*i*(t:K)^4=0 := by
    rw [ew]
    unfold right at h
    linear_combination (t:K)^4*h
  have e : (((real4 a b t:ℤ):ℚ):K)+i*(((imag4 a b t:ℤ):ℚ):K)=0 := by
    unfold real4 imag4
    push_cast
    unfold w at cleared
    linear_combination cleared-
      (6*(a:K)^2*b^2-24*(a:K)^2*b*t+6*a*(b:K)^2*t-72*a*b*(t:K)^2-
        (b:K)^4+8*(b:K)^3*t-54*b*(t:K)^3+i^2*((b:K)^4-8*(b:K)^3*t)+
        i*(4*a*(b:K)^3-24*a*(b:K)^2*t+2*(b:K)^3*t-36*(b:K)^2*t^2))*hi
  obtain ⟨r,j⟩ := split hi _ _ e
  exact descent t.natAbs pos rfl (a:=a) (b:=b) (by exact_mod_cast r) (by exact_mod_cast j)

theorem no_critical {i a b : K} (hi : i^2= -1) (x y : ℚ)
    (value : a+b=x+i*(y:K)+1) (critical : 3*a+2*b=x+i*(y:K))
    (ram : disc a b (-i*(x+i*(y:K))) (-i)=0) : False := by
  let c := x+i*(y:K)
  have ha : a= -c-2 := by unfold c; linear_combination critical-2*value
  have hb : b=2*c+3 := by unfold c; linear_combination 3*value-critical
  rw [ha,hb] at ram
  change disc (-c-2) (2*c+3) (-i*c) (-i)=0 at ram
  have nz : -4+4*i≠0 := by
    intro e
    have h : i=1 := by linear_combination e/4
    rw [h] at hi
    norm_num at hi
  apply obstruction hi x y
  change right i c=0
  apply mul_left_cancel₀ nz
  unfold disc at ram
  unfold right
  linear_combination ram-(4*c^4+8*c^3+i*(-4*c^4-8*c^3))*hi

end D19.Third
