import D19.Many

/-! The eight-label equality case. All counts here are on the
normalization of the image. The hyperbolic arc construction is used
only after exhausting the ramification and genus-defect budgets. -/
namespace D19.Eight
open Finset

structure Visits where
  a : ℤ
  b : ℤ
  h : ℤ
  g : ℤ
  e : ℤ
  br : ℤ
  c : Fin 8 → ℤ
  p : Fin 8 → ℤ
  spare : ℤ
  pos : 0<b
  ordered : b≤a
  genus : 0≤h
  cover : 0<e
  low : g≤1
  rh : 4*(g-1)=e*(4*h-4+br)
  counts : ∀ i, 0≤c i ∧ c i≤p i ∧ p i≤a ∧ (a-p i)%2=0
  ramification : 8*a - (∑ i, p i) ≤ 2*(2*a+2*h-2)
  unmatched : ∑ i, (p i-c i) ≤ br
  singular : (∑ i, c i*(c i-1))+2*spare = 2*(a-1)*(b-1)-2*h
  rem : 0≤spare

namespace Visits
variable (V : Visits)

def mass := ∑ i, V.c i
def energy := ∑ i, (2*V.c i-V.a)^2

theorem branch : V.br ≤ 4-4*V.h := by
  by_contra! ht
  linarith only [V.low,V.rh,mul_pos V.cover (show 0<4*V.h-4+V.br by linarith)]

theorem lower : 4*V.a ≤ V.mass := by
  have h := V.unmatched
  rw [sum_sub_distrib] at h
  unfold mass
  linarith only [h,V.branch,V.ramification]

theorem budget :
    V.energy + 4*(V.a-1)*(V.mass-4*V.a) + 8*(V.a-1)*(V.a-V.b) +
      8*V.h + 8*V.spare = 8 := by
  have eq : V.energy = ∑ i, (4*(V.c i*(V.c i-1))-4*(V.a-1)*V.c i+V.a^2) := by
    apply sum_congr rfl
    intro i _
    ring
  rw [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold mass
  push_cast
  linarith only [V.singular]

theorem part (i : Fin 8) : (2*V.c i-V.a)^2 ≤ V.energy :=
  single_le_sum (f:=fun j => (2*V.c j-V.a)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem zero_le : 0 ≤ V.energy := sum_nonneg fun _ _ => sq_nonneg _

theorem two (ha : V.a=2) : False := by
  have localBound (i : Fin 8) : V.c i ≤ V.c i*(V.c i-1)+(V.p i-V.c i) := by
    obtain ⟨a,b,c,d⟩ := V.counts i
    have opts : V.c i=0 ∨ V.c i=1 ∨ V.c i=2 := by omega
    rcases opts with t|t|t <;> rw [t] <;> omega
  have s := sum_le_sum (s:=univ) (fun i _ => localBound i)
  rw [sum_add_distrib] at s
  have sl := V.singular
  have l := V.lower
  unfold mass at l
  rw [ha] at sl l
  have := V.ordered
  have := V.genus
  have := V.unmatched
  have := V.rem
  have := V.branch
  omega

theorem energy_three (ha : V.a=3) : 8 ≤ V.energy := by
  have unit (i : Fin 8) : 1≤(2*V.c i-V.a)^2 := by
    have nz : 2*V.c i-V.a ≠ 0 := by omega
    have := sq_pos_of_ne_zero nz
    omega
  have s := sum_le_sum (s:=univ) (fun i _ => unit i)
  simpa [energy] using s

def Tight : Prop :=
  V.b=V.a ∧ V.mass=4*V.a ∧ V.br=4-4*V.h ∧
    (∑ i, V.p i)=V.mass+V.br ∧ V.g=1 ∧
    V.energy+8*V.h+8*V.spare=8 ∧ 0≤V.spare ∧ V.spare≤1 ∧
    ∀ i, 1≤V.c i

theorem tight (ha : 3≤V.a) : V.Tight := by
  have h := V.genus
  have r := V.rem
  have z := V.zero_le
  have ma : 0≤V.mass-4*V.a := by have := V.lower; omega
  have w : 0≤V.a-V.b := by have := V.ordered; omega
  have eq := V.budget
  have p : 0≤4*(V.a-1)*(V.mass-4*V.a) := mul_nonneg (by omega) ma
  have q : 16*(V.a-V.b)≤8*(V.a-1)*(V.a-V.b) :=
    mul_le_mul_of_nonneg_right (by omega) w
  have same : V.b=V.a := by omega
  rw [same,sub_self,mul_zero] at eq
  have massEq : V.mass=4*V.a := by
    by_contra ht
    have l : 4*(V.a-1)*1 ≤ 4*(V.a-1)*(V.mass-4*V.a) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    have := V.energy_three (by omega)
    omega
  rw [massEq,sub_self,mul_zero] at eq
  have un := V.unmatched
  rw [sum_sub_distrib,← mass,massEq] at un
  have br := V.branch
  have ram := V.ramification
  have be : V.br=4-4*V.h := by omega
  have rh := V.rh
  rw [be,show 4*V.h-4+(4-4*V.h)=0 by ring,mul_zero] at rh
  refine ⟨same,massEq,be,by omega,by omega,by omega,r,by omega,?_⟩
  intro i
  have l := V.part i
  have c := (V.counts i).1
  by_contra hn
  rw [show V.c i=0 by omega] at l
  nlinarith only [l,ha,eq,h,r,sq_nonneg (V.a-3)]

/-- Count data for the embedded geodesic graph. The total Euler
characteristic of the cut faces is chi. Only disk faces can contribute
positively. The lower bound of three sides uses negative curvature. -/
structure ArcCount (V : Visits) where
  crossing : ℤ
  vertices : ℤ
  edges : ℤ
  chi : ℤ
  disks : ℤ
  left : crossing≤V.spare
  vertex : vertices=8+crossing
  valence : 2*edges=2*V.mass+4*crossing
  euler : vertices-edges+chi=2
  cut : chi≤disks
  sides : 3*disks≤2*edges

theorem small (ha : 3≤V.a) (G : ArcCount V) : V.a=3 ∨ V.a=4 := by
  obtain ⟨_,m,_,_,_,_,_,r,_⟩ := V.tight ha
  obtain ⟨_,_,_,_,_,l,v,e,t,c,s⟩ := G
  omega

theorem reduce (mesh : 3≤V.a → V.Tight → Nonempty (ArcCount V)) :
    (V.a=1 ∧ V.b=1) ∨ (V.Tight ∧ (V.a=3 ∨ V.a=4)) := by
  by_cases h : 3≤V.a
  · obtain ⟨G⟩ := mesh h (V.tight h)
    exact Or.inr ⟨V.tight h,V.small h G⟩
  · have hn : V.a ≠ 2 := fun e => V.two e
    have := V.ordered
    have := V.pos
    left
    omega

end Visits
end D19.Eight
