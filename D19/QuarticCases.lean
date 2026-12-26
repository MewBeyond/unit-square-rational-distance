import D19.QuarticWitnesses

/-! Real conjugate slots, the fixed-curve argument for a repeated singleton,
the parity obstruction at a triple vertex, and the two quadratic fibres. -/
namespace D19.QuarticCases
open Picard

def event : List ℕ := [0,1,2,4,8,3,5,6,9,10,12]
def single (i : ℕ) := [1,2,4,8].contains i
def pair (i : ℕ) := [3,5,6,9,10,12].contains i
def opposite (i : ℕ) := i==6 || i==9
def sumset (i j : ℕ) := [0,i,j,i ^^^ j]
def vertices (odd : Bool) (i j : ℕ) :=
  (List.range 4).all fun a =>
    if ((if odd then j else i ^^^ j).testBit a == odd) then true else
      (sumset i j).any fun h => h == inertia (3-a) || h ^^^ inertia a == inertia (3-a)

def compatible (i j : ℕ) :=
  i==j || (!pair i && !pair j) || (pair i && pair j && i ^^^ j == 15)

def possible (i j : ℕ) :=
  i==j ||
  (single i && single j && opposite (i ^^^ j)) ||
  (opposite i && opposite j && i ^^^ j == 15)

theorem slots :
    event.all (fun i => event.all (fun j =>
      !(vertices false i j && compatible i j) || possible i j))=true ∧
    event.all (fun j => !vertices true 15 j || opposite j)=true := by decide +kernel

theorem single_repeat {n₀ n₁ n₂ n₃ x y : ℤ}
    (lo : 4≤n₀+n₁+n₂+n₃) (u : n₃≤4) (pos : 0≤n₀)
    (a : 0≤x) (b : 0≤y) (e : x+y=4)
    (fixed : 4*x*y+n₀≤n₃)
    (adj : n₀+n₁+n₂+n₃+2*(x^2+y^2)≤32) : False := by
  have h : x=0 ∨ x=4 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
  rcases h with h|h|h|h|h <;> subst x <;> norm_num at * <;> nlinarith

theorem disjoint {i j c d : ℤ} (u : i+j+c≤2*i) (v : i+j+d≤2*j)
    (hp : 0≤c) (hq : 0≤d) : i=j ∧ c=0 ∧ d=0 := by omega

def infinityTest :=
  let ps := Canonical.split 8 rows
  let w := ps.1.foldl (fun t p => reduce p t) ((0,[8,8,0,0,0,0,0,0]):Row)
  let v := Canonical.code ps.2
  (w.1 == 0 || v.contains w.1) &&
    v.all (fun x => x &&& 0xFFFFFFFF != 0 || x==0)

def tripleTest (a b c d z w : ℕ) :=
  a+b+c+d != 3 || a+d+z+w != 4 ||
  8*(a*a+b*b+c*c+d*d+1)+4*(w*w+(4-w)*(4-w))>96 ||
  16*(a*b+c*d)+8*w*(4-w)>32 ||
  16*(a*c+b*d)+8*w*(4-w)>32

def triples :=
  let xs := List.range 4
  xs.all fun a => xs.all fun b => xs.all fun c => xs.all fun d =>
    (List.range 2).all fun z => [0,2,4].all (tripleTest a b c d z)

set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
set_option Elab.async false

theorem triple_vertex : infinityTest=true ∧ triples=true := by decide +kernel

theorem harmonic_ratio {K : Type*} [Field K] [CharZero K] {i : K} (hi : i^2= -1)
    {u v a c : K} (nz : 8*(1+i)*a*c≠0)
    (first : u^2=8*(1+i)*a*c) (second : v^2=8*i*(1+i)*a*c)
    (x y : ℚ) (rep : v/u=(x:K)+i*(y:K)) : False := by
  have h : (v/u)^2=i := by
    rw [div_pow,first,second,div_eq_iff nz]
    ring
  rw [rep] at h
  have eq : (((x^2-y^2:ℚ):K))+i*(((2*x*y-1:ℚ):K))=0 := by
    push_cast
    linear_combination h-(y:K)^2*hi
  obtain ⟨r,s⟩ := BranchCubic.split hi _ _ eq
  exact CubicEvents.nonsquare 0 1 x y r (by linarith) (Or.inr ⟨rfl,rfl⟩)

theorem no_adjacent (a b : ℚ) (h : a^2-b^2= -8) (e : 2*a*b=0) : False := by
  have ha : a=0 := by
    have hh : a*b=0 := by linarith
    rcases mul_eq_zero.mp hh with k|k
    · exact k
    · rw [k] at h; nlinarith [sq_nonneg a]
  rw [ha] at h
  exact Rational.no_sqrt_two (b/2) (by linarith)

def Certified : Prop :=
    (∀ w∈QuarticWitnesses.witnesses, ∀ z : ℚ, NoRoot.value z 1 w.2≠0) ∧
    event.all (fun i => event.all (fun j =>
      !(vertices false i j && compatible i j) || possible i j))=true ∧
    event.all (fun j => !vertices true 15 j || opposite j)=true ∧
    infinityTest=true ∧ triples=true

theorem certified : Certified :=
  ⟨QuarticWitnesses.nonvanishing,slots.1,slots.2,triple_vertex⟩

end D19.QuarticCases
