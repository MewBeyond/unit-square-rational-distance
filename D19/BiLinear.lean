import D19.BiCoverage

/-! Linear conditions from grid hits, followed by binary tangency conditions.
The only exceptional pencils are tested in the quadratic algebra of a root. -/
namespace D19.Biquadratic
open Graphs (G sub mul conjG xy)
open Conics (Mask Vec z o add neg sq four delta val dot kernel cubics)
open Higher (E)

def mono (i : ℕ) (bar deriv : Bool) : Vec :=
  if i == 4 then (if deriv then [z,o,z] else [o,z,z])
  else
    let u := if bar then conjG (xy i) else xy i
    if deriv then [add u u,o,z] else [sq u,u,o]

def row (p : ℕ × ℕ) (d : ℕ) : Vec :=
  (mono p.1 false (d==1)).flatMap fun x => (mono p.2 true (d==2)).map (mul x)

def tang (i : ℕ) (bar : Bool) (v : Vec) : G :=
  let r := mono i bar false
  let coeff := fun k => dot r ([0,1,2].map fun j => val v (if bar then 3*k+j else 3*j+k))
  delta (coeff 0) (coeff 1) (coeff 2)

/-- A binary quartic with nonzero leading coefficient a is a square over
the algebraic closure exactly when its last two coefficients agree with
the square obtained by matching the first three. -/
def leading (a b c d e : G) : Bool :=
  let f := sub (four (mul a c)) (sq b)
  mul (8,0) (mul (sq a) d) == mul b f &&
    mul (64,0) (mul (mul a (sq a)) e) == Conics.sq f

def squareD (v : Vec) : Bool :=
  let q := fun i => delta (val v i) (val v (i+1)) (val v (i+2))
  let t := fun i j =>
    let f := fun k => add (val v (i+k)) (val v (j+k))
    sub (sub (delta (f 0) (f 1) (f 2)) (q i)) (q j)
  let a := q 0
  let b := t 0 3
  let c := add (t 0 6) (q 3)
  let d := t 3 6
  let e := q 6
  if a != z then leading a b c d e else if e != z then leading e d c b a
  else b==z && d==z

/-- In the two exceptional pencils the first mark is infinity. A cubic
discriminant with nonzero norm proves four simple roots including infinity.
An at most quadratic discriminant with double root proves reducibility. -/
def rootTest (v w : Vec) (q : Vec → G) : Bool :=
  let a := q v
  let c := q w
  let b := sub (sub (q (v.zipWith add w)) a) c
  let r := delta a b c
  let m := E.times r
  let s := fun x => m x x
  let nz := fun x : E => sub (sq x.1) (mul r (sq x.2)) != z
  let D := fun x y z => E.minus (s y) (E.int 4 (m x z))
  let f := fun i => (sub (mul (add c c) (val v i)) (mul b (val w i)),val w i)
  let h := fun i => D (f i) (f (i+1)) (f (i+2))
  let t := fun i j =>
    let u := fun k => E.plus (f (i+k)) (f (j+k))
    E.minus (E.minus (D (u 0) (u 1) (u 2)) (h i)) (h j)
  let A := t 0 3
  let B := E.plus (t 0 6) (h 3)
  let C := t 3 6
  let L := h 6
  let u := E.minus (m (s B) (s C)) (E.int 4 (m (m A C) (s C)))
  let g := E.minus (E.minus u (E.int 4 (m (m B L) (s B)))) (E.int 27 (s (m A L)))
  let disc := E.plus g (E.int 18 (m (m A B) (m C L)))
  c != z && h 0 == E.zero &&
    ((A==E.zero && D B C L == E.zero) || (nz A && nz disc))

def linear (M : Mask) : Bool :=
  let rows := (M.2.2.eraseDups.map (row · 0)) ++
    match duplicate M with
    | none => []
    | some p => [row p 1,row p 2]
  let qs := M.1.map (tang · false) ++ M.2.1.map (tang · true)
  match kernel 9 rows with
  | [] => true
  | [v] => qs.any (fun q => q v != z) || squareD v
  | [v,w] =>
    (kernel 4 (qs.flatMap (cubics v w))).isEmpty ||
      qs.any (fun q => rootTest v w q || rootTest w v q)
  | _ => false

def checked (b : Batch) := b.all fun w => linear w.1

end D19.Biquadratic
