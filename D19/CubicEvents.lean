import D19.BranchCubic

/-! Odd visits for a rational plane cubic defined over Q. One slot
represents a conjugate pair, with zero, one or two labels. -/
namespace D19.CubicEvents
open Graphs (G xy mul sub conjG)
open Conics (labels perms rename)

def slots : List (List ℕ) :=
  [[]] ++ labels.map (fun i => [i]) ++
  labels.flatMap fun i => (labels.filter (fun j => i<j)).map fun j => [i,j]

def pairs := (slots.zipIdx).flatMap (fun e => (slots.drop e.2).map (e.1,·))

def fibres := [1,3].flatMap fun a => [1,3].flatMap fun b =>
  [1,3].flatMap fun c => [1,3].map fun d => ([a,b,c,d] : List ℕ)

abbrev Pattern := List ℕ × List ℕ × List ℕ
def patterns : List Pattern := pairs.flatMap fun e => fibres.map fun p => (p,e.1,e.2)

def occurs (p : Pattern) (i : ℕ) := p.2.1.count i+p.2.2.count i
def diagonal (p : Pattern) (i : ℕ) := rename p.1 i-occurs p i

def feasible (p : Pattern) :=
  labels.all (fun i => occurs p i ≤ rename p.1 i && diagonal p i ≤ 2) &&
  (labels.filter (fun i => diagonal p i == 2)).length ≤ 1

def ramification (p : Pattern) := p.1.contains 3

def vertices (p : Pattern) :=
  labels.all fun i => diagonal p i != 1 || occurs p (3-i) != 0

def complexPoints (p : Pattern) :=
  (p.2.1.length != 2 && p.2.2.length != 2) || labels.all fun i => occurs p i != 0

def value (i j k : ℕ) := mul (sub (xy i) (xy k)) (conjG (sub (xy j) (xy k)))
def obstruction (z : G) : Bool := z.1^2+z.2^2 == 2 || (z.1==0 && z.2^2==1)

theorem off_values :
    labels.all (fun i => labels.all (fun j => labels.all (fun k =>
      i==j || i==k || j==k || obstruction (value i j k)))) = true := by decide

theorem nonsquare (a b x y : ℚ) (ha : x^2-y^2=a) (hb : 2*x*y=b)
    (h : a^2+b^2=2 ∨ (a=0 ∧ b^2=1)) : False := by
  rcases h with h | ⟨e,h⟩
  · apply Rational.no_sqrt_two (x^2+y^2)
    rw [← ha,← hb] at h
    linear_combination h
  · rw [← hb] at h
    have u : x^2=y^2 := by linarith
    have k : (2*x^2)^2=1^2 := by linear_combination h+4*x^2*u
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp k with p|p
    · exact Rational.no_sqrt_two (2*x) (by linarith)
    · nlinarith [sq_nonneg x]

/-- A point given by a grid cell is on the perpendicular bisector
of vertices a and b iff their two squared distances agree. -/
def onBisector (a b i j : ℕ) := value i j a == value i j b

def collinear (p : Pattern) : Bool :=
  match p.2 with
  | ([i,j],[a,b]) =>
    let onLine := fun x y =>
      let test := onBisector x y
      test i j && test j i && test a b && test b a &&
      [i,j,a,b].eraseDups.length==4 ||
      (test x y && test y x && x != y &&
        labels.any fun k => diagonal p k == 2 && test k k)
    onLine i j || onLine a b
  | _ => false

def finalShape (p : Pattern) : Bool :=
  perms.any fun r =>
    let x := rename r 0
    let y := rename r 1
    let j := rename r 2
    let k := rename r 3
    p.2.1.length==1 && p.2.2.length==1 && diagonal p x==2 && diagonal p y==0 &&
    diagonal p j==1 && diagonal p k==1 && rename p.1 j==1 && rename p.1 k==1

def one := patterns.filter feasible
def two := one.filter ramification
def three := two.filter vertices
def four := three.filter complexPoints
def last := four.filter (fun p => !(collinear p))

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

theorem complete : slots.length=11 ∧ pairs.length=66 ∧ fibres.length=16 ∧
    patterns.length=1056 ∧ one.length=178 ∧ two.length=146 ∧ three.length=88 ∧
    four.length=20 ∧ last.length=8 ∧ last.all finalShape = true := by decide +kernel

end D19.CubicEvents
