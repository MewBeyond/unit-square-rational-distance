import D19.HigherMasks

/-! Arithmetic in Z[i][X,Y]/(X²-s, Y²-t) on four Gaussian coordinates.
This representation includes all sign choices, even for reducible quadratics. -/
namespace D19.Higher
open Conics (o z)
open Graphs (G mul xy sub bracket conjG)

/-- Homogeneous mark coordinates. -/
def mark (j : ℕ) : G × G := if j==4 then (o,z) else (xy j,o)
def br (i j : ℕ) : G := if i==j then z else bracket i j
def vr (i j : ℕ) := conjG (br i j)

abbrev E := G × G
namespace E
def zero : E := (z,z)
def const (u : G) : E := (u,z)
def plus (a b : E) : E := (Conics.add a.1 b.1,Conics.add a.2 b.2)
def minus (a b : E) : E := (sub a.1 b.1,sub a.2 b.2)
def scale (u : G) (a : E) : E := (mul u a.1,mul u a.2)
def times (r : G) (a b : E) : E :=
  (Conics.add (mul a.1 b.1) (mul r (mul a.2 b.2)), Conics.add (mul a.1 b.2) (mul a.2 b.1))
def prod := times (2,0)
def int (c : ℤ) := scale (c,0)
def neg (a : E) := minus zero a
end E

abbrev T := E × E
abbrev Algebra := G × G
namespace T
def X : T := ((z,o),E.zero)
def Y : T := (E.zero,E.const o)
def const (u : G) : T := (E.const u,E.zero)
def plus (a b : T) : T := (E.plus a.1 b.1,E.plus a.2 b.2)
def minus (a b : T) : T := (E.minus a.1 b.1,E.minus a.2 b.2)
def scale (u : G) (a : T) : T := (E.scale u a.1,E.scale u a.2)
def times (r : Algebra) (a b : T) : T :=
  let m := E.times r.1
  (E.plus (m a.1 b.1) (E.scale r.2 (m a.2 b.2)),E.plus (m a.1 b.2) (m a.2 b.1))
def vec (a : T) : Conics.Vec := [a.1.1,a.1.2,a.2.1,a.2.2]
def ideal (r : Algebra) (eqs : List T) (obstruction : T) : Bool :=
  let rows := eqs.flatMap (fun f => [vec f,vec (times r f X),vec (times r f Y),
    vec (times r (times r f X) Y)])
  (Conics.kernel 4 rows).all (fun v => Conics.dot v (vec obstruction) == z)
end T

/-- Coefficients of c [U,A_i] (l U_0 + m U_1)^2. -/
structure Cubic where
  a : T
  b : T
  c : T
  d : T

def form (r : Algebra) (i : ℕ) (k : G) (l m : T) : Cubic :=
  let p := T.times r l l
  let q := T.scale (2,0) (T.times r l m)
  let s := T.times r m m
  let x := mul k (mark i).2
  let y := mul k (mark i).1
  ⟨T.scale x p,T.minus (T.scale x q) (T.scale y p),T.minus (T.scale x s) (T.scale y q),
   T.scale (Conics.neg y) s⟩

def combination (p q : Cubic) (a b j : ℕ) : Cubic :=
  let pair := fun u v => T.plus (T.scale (vr j b) u) (T.scale (vr a j) v)
  ⟨pair p.a q.a,pair p.b q.b,pair p.c q.c,pair p.d q.d⟩

def assignedDisc (r : Algebra) (f : Cubic) (i : ℕ) : T :=
  let m := T.times r
  let delta := fun a b c => T.minus (m b b) (T.scale (4,0) (m a c))
  if i==4 then delta f.b f.c f.d
  else
    let b := T.plus f.b (T.scale (xy i) f.a)
    let c := T.plus f.c (T.scale (xy i) b)
    delta f.a b c

def cubicDisc (r : Algebra) (f : Cubic) : T :=
  let m := T.times r
  let s := T.scale
  let b := m f.b f.b
  let c := m f.c f.c
  let t := m f.a f.d
  let u := T.minus (T.minus (m b c) (s (4,0) (m (m f.a f.c) c)))
    (s (4,0) (m (m f.b f.d) b))
  T.plus (T.minus u (s (27,0) (m t t))) (s (18,0) (m (m f.b f.c) t))

def ratioPair (a b c d u v : ℕ) :=
  (mul (vr v b) (br u c),mul (vr v d) (br u a))

/-- The first two assigned one-odd-point fibres are (a,b),(c,d).
The three remaining matches determine the quotient of the two linear forms. -/
def cubicTest (one : List ℕ) (hits : List (ℕ × ℕ)) (a b c d u v w j t l : ℕ) : Bool :=
  let h := ratioPair a b c d
  let n := h u v
  let x := h w j
  let y := h t l
  let D := mul n.1 (mul x.2 y.2)
  let r : Algebra := (mul (mul D n.2) (mul x.1 y.2),mul (mul D n.2) (mul y.1 x.2))
  let m := T.times r
  let s := T.scale (br t u) (T.minus T.X T.Y)
  let p := T.scale (br t w) (T.minus T.Y (T.const D))
  let L := T.scale D s
  let R := m T.X p
  let eval := fun k f g => T.plus (T.scale (br k w) f) (T.scale (br k u) g)
  let line := fun f g =>
    (T.plus (T.scale (mark w).2 f) (T.scale (mark u).2 g),
     T.minus (T.scale (Conics.neg (mark w).1) f) (T.scale (mark u).1 g))
  let A := line L R
  let B := line s p
  let P := form r a n.1 A.1 A.2
  let Q := form r c (mul n.2 (mul D D)) B.1 B.2
  let F := fun k => combination P Q b d k
  let tests := (one.filter (fun k => k != b && k != d)).map (fun k =>
    match hits.find? (fun e => e.2==k) with
    | none => cubicDisc r (F k)
    | some e => assignedDisc r (F k) e.1)
  let nz := m (m s p) (m (T.minus T.X (T.const D)) (m (eval c L R) (eval a s p)))
  D  !=  z && T.ideal r tests nz

def cubicCheck (g : Conics.Mask) : Bool :=
  let one := g.2.1
  let hits := g.2.2
  match hits.filter (fun h => one.contains h.2) with
  | (a,b)::(c,d)::_ =>
    match hits.filter (fun h => h.1 != a && h.1 != c) with
    | [(u,v),(w,j),(t,l)] => cubicTest one hits a b c d u v w j t l
    | _ => false
  | _ => false

def five := cubicReps.filter fun e => e.1.2.2.length == 5
def four := cubicReps.filter fun e => e.1.2.2.length == 4

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem five_checks : five.length=34 ∧ five.all (fun e => cubicCheck e.1) = true := by decide

end D19.Higher
