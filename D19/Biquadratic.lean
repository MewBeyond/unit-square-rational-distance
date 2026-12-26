import D19.BiNormal

/-! Final finite checks and identities for the eight plane quartics. -/
namespace D19.Biquadratic
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem linear00 : checked masks00 = true := by decide +kernel
theorem linear11 : checked masks11 = true := by decide +kernel
theorem linear12 : checked masks12 = true := by decide +kernel

theorem counts :
    doubles.length=70 ∧ singles.length=36 ∧ (doubles.map Prod.snd).sum=750 ∧
    (singles.map Prod.snd).sum=320 := by decide +kernel

theorem no_singles : singles.all (fun w => simple w.1) = true := by decide +kernel
theorem solutions : surviving = answer := by decide +kernel
theorem conditions_derived : answer.map (fun w => conditions w.1) = roots := by decide +kernel

variable {K : Type*} [Field K]

def G (L X Y : K) : K := (Y*(L*X+1)-(X+L))^2-4*L*X*(Y-1)^2

theorem normalization {t s k : K} (p : t*(k*s+1)=s+k) : G (k^2) (s^2) (t^2)=0 := by
  have e : t^2*(k*s+1)^2=(s+k)^2 := by rw [← mul_pow,p]
  unfold G
  linear_combination (t^2*(k*s-1)^2-(s-k)^2)*e

theorem discriminant (L X : K) :
    (-2*(L*X+1)*(X+L)+8*L*X)^2-4*((L*X+1)^2-4*L*X)*((X+L)^2-4*L*X)
      = 16*L*X*(L-1)^2*(X-1)^2 := by ring

theorem quartic_equation (L X Y : K) :
    G L X Y = L^2*(X*Y-1)^2-2*L*((X*Y+1)*(X+Y)-4*X*Y)+(X+Y)^2-4*X*Y := by
  unfold G; ring

theorem reduce_quartic {L X Y : K} (p : L^2+4*L-4=0) (mem : G L X Y=0) :
    4*(X*Y-1)^2+(X+Y)^2-4*X*Y=L*(2*(2*(X*Y-1)^2+(X*Y+1)*(X+Y)-4*X*Y)) := by
  rw [quartic_equation] at mem
  linear_combination mem-(X*Y-1)^2*p

theorem plane_coordinates {i X Y x y : K} (hi : i^2= -1)
    (a : X*(1+i)=x+i*y) (b : Y*(1-i)=x-i*y) :
    2*(X+Y)=2*(x+y) ∧ 2*(X*Y)=x^2+y^2 := by
  constructor
  · linear_combination (1-i)*a+(1+i)*b+(X+Y-2*y)*hi
  · linear_combination (Y*(1-i))*a + (x+i*y)*b + (X*Y-y^2)*hi

def newCount := (surviving.map fun w => if w.1.1 == [0,4] then w.2*2 else 0).sum

theorem totals : newCount=8 ∧ 106+newCount*(16/4)=138 := by
  unfold newCount
  rw [solutions]
  decide

def Certified : Prop :=
  check 0 0 masks00 45 = true ∧ check 1 1 masks11 505 = true ∧
  check 1 2 masks12 480 = true ∧ check 2 2 masks22 1070 = true ∧
  checked masks00 = true ∧ checked masks11 = true ∧ checked masks12 = true ∧
  singles.all (fun w => simple w.1) = true ∧ surviving = answer ∧
  answer.map (fun w => conditions w.1) = roots ∧ 106+newCount*(16/4)=138

theorem certified : Certified := ⟨covers00,covers11,covers12,covers22,
  linear00,linear11,linear12,no_singles,solutions,conditions_derived,totals.2⟩

end D19.Biquadratic
