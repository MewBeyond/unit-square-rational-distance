import D19.SmallGraphChecks

/-! A third one-odd-point fibre forces a linear interpolation constraint
and one binary quadratic. Arithmetic over Z[i,√2] throughout. -/
namespace D19.Higher.Quintic
open Graphs (mul sub)
open Conics (z o)
open E (plus minus prod zero)

abbrev Vector := List E
def atIndex (v : Vector) (i : ℕ) : E := v[i]?.getD zero
def dot (x y : Vector) := (x.zipWith prod y).foldl plus zero

def restrict (r : Vector) : List Vector → List Vector
  | [] => []
  | v::vs =>
    let a := dot r v
    if a==zero then v::restrict r vs
    else vs.map fun w =>
      let b := dot r w
      w.zipWith (fun x y => minus (prod a x) (prod b y)) v

def basis : List Vector :=
  Graphs.indices.map (fun j => Graphs.indices.map (fun i => E.const (if i==j then o else z)))

abbrev Quad := E × E × E
def qadd (f g : Quad) : Quad := (plus f.1 g.1,plus f.2.1 g.2.1,plus f.2.2 g.2.2)
def qscale (c : E) (f : Quad) : Quad := (prod c f.1,prod c f.2.1,prod c f.2.2)
def qev (f : Quad) (p : Graphs.G × Graphs.G) :=
  plus (plus (E.scale (mul p.1 p.1) f.1) (E.scale (mul p.1 p.2) f.2.1))
    (E.scale (mul p.2 p.2) f.2.2)
def qzero : Quad := (zero,zero,zero)

/-- Eight times the interpolation basis term times the sign-adjusted mark value. -/
def term (i j k b : ℕ) (sgn : Bool) : Quad :=
  let h := E.scale (mul (inv2 i j) (inv2 i k)) (toggle sgn (eta2 i b))
  let p := mark j
  let q := mark k
  (E.scale (mul p.2 q.2) h,
   E.scale (Conics.neg (Conics.add (mul p.1 q.2) (mul p.2 q.1))) h,E.scale (mul p.1 q.1) h)

structure Row where
  j : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  f : Quad
  g : Quad
  h : Quad
  y : E

def row (j a b c d : ℕ) (x₁ x₂ x₃ x₄ : Bool) : Row :=
  ⟨j,a,b,c,d,term a b c j x₁,term b a c j x₂,term c a b j x₃,E.int 4 (toggle x₄ (eta2 d j))⟩

def equation (r : Row) : Vector :=
  Graphs.indices.map fun i =>
    if i==r.a then qev r.f (mark r.d)
    else if i==r.b then qev r.g (mark r.d)
    else if i==r.c then qev r.h (mark r.d)
    else if i==r.d then E.neg r.y else zero

def recover (r : Row) (w : Vector) : Quad :=
  qadd (qadd (qscale (atIndex w r.a) r.f) (qscale (atIndex w r.b) r.g))
    (qscale (atIndex w r.c) r.h)

def sixth (r : Row) (w : Vector) : E :=
  let s := qev (recover r w) ((2,0),o)
  let p := mark r.j
  E.scale (sub (mul (2,0) p.2) p.1) (prod s s)

def test (x y z : Row) (w : Vector) : E :=
  minus (plus (E.scale (vr z.j y.j) (sixth x w)) (E.scale (vr x.j z.j) (sixth y w)))
    (E.scale (vr x.j y.j) (sixth z w))

/-- [U,A_j] times the square of a binary quadratic. -/
def coefficients (j : ℕ) (q : Quad) :=
  let a := q.1
  let b := q.2.1
  let c := q.2.2
  let sq := [prod a a,E.int 2 (prod a b), plus (prod b b) (E.int 2 (prod a c)),
    E.int 2 (prod b c),prod c c]
  let s := mark j
  ((sq.map (E.scale s.2))++[zero]).zipWith minus (zero::sq.map (E.scale s.1))

/-- Nonvanishing of the discriminant of a binary quartic. -/
def separable : Vector → Bool
  | [a,b,c,d,e] =>
    let i := plus (minus (E.int 12 (prod a e)) (E.int 3 (prod b d))) (prod c c)
    let j := minus (minus (minus (plus (E.int 72 (prod (prod a c) e))
      (E.int 9 (prod (prod b c) d))) (E.int 27 (prod a (prod d d))))
      (E.int 27 (prod e (prod b b)))) (E.int 2 (prod c (prod c c)))
    E.int 4 (prod i (prod i i)) != prod j j
  | _ => false

def ramificationFree (x y : Row) (w : Vector) (j : ℕ) : Bool :=
  let l := coefficients x.j (recover x w)
  let r := coefficients y.j (recover y w)
  let p := l.zipWith (fun s t => plus (E.scale (vr j y.j) s) (E.scale (vr x.j j) t)) r
  if j==4 then atIndex p 0==zero && separable (p.drop 1)
  else
    let q := (p.scanl (fun s t => plus t (E.scale (Graphs.xy j) s)) zero).drop 1
    atIndex q 5==zero && separable (q.take 5)

/-- A nonzero weight factor x*S+y*T is known to vanish at a disallowed point.
Certify a factorization using only multiplication, then test the other root. -/
def factor (f g : Vector) (a b c : E) (i : ℕ) : Option Vector :=
  let x := atIndex f i
  let y := atIndex g i
  let (d,e,r) := if x==zero then (b,c,y) else
    (prod a x,minus (prod b x) (prod a y),prod x x)
  if r != zero && (d != zero || e != zero) && prod x d==prod r a &&
      plus (prod y d) (prod x e)==prod r b && prod y e==prod r c
  then some (f.zipWith (fun u v => minus (prod e u) (prod d v)) g)
  else none

def check (x y z : Row) (u v : ℕ) : Nat :=
  let V := [x,y,z].foldl (fun b r => restrict (equation r) b) basis
  if Graphs.indices.any (fun i => V.all (fun w => atIndex w i==zero)) then 1
  else match V with
  | [f,g] =>
    let a := test x y z f
    let c := test x y z g
    let b := minus (minus (test x y z (f.zipWith plus g)) a) c
    match Graphs.indices.findSome? (factor f g a b c) with
    | some w =>
      if w.contains zero then 2
      else if ramificationFree x y w u && ramificationFree x y w v then 3
      else 0
    | none => 0
  | _ => 0

abbrev Signs5 := Bool × Bool × Bool × Bool × Bool
def cases := [false,true].flatMap fun i => [false,true].flatMap fun j =>
  [false,true].flatMap fun k => [false,true].flatMap fun m => [false,true].map fun n =>
    (i,j,k,m,n)

def trial (a b c u v : ℕ) (s : Signs5) :=
  let (i,j,k,m,n) := s
  let p := row a b c u v false false false false
  let q := row b a c u v false false i j
  let r := row c a b u v false k m n
  check p q r u v

def results (a b c u v : ℕ) := cases.map (trial a b c u v)

end D19.Higher.Quintic
