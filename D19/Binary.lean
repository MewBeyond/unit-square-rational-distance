import D19.GraphAlgebra

/-! Low-to-high coefficient lists for a single parameter over Z[i,√2].
All pseudo-division steps clear the leading coefficient rather than dividing. -/
namespace D19.Higher
open Graphs (G mul sub conjG)
open Conics (o z)

def normSq (g : G) := mul g (conjG g)
def eta2 (i j : ℕ) : E :=
  if normSq (br i j)==o then E.const (mul (2,0) (vr i j)) else (z,vr i j)
def inv2 (i j : ℕ) : G :=
  if normSq (br i j)==o then mul (2,0) (vr i j) else vr i j
def normRt (i j : ℕ) : E := if normSq (br i j)==o then E.const o else (z,o)
def bar (x : E) : E := (conjG x.1,conjG x.2)
def toggle (b : Bool) (x : E) := if b then E.neg x else x

abbrev Poly := List E
namespace Poly
def one : Poly := [E.const o]
def param : Poly := [E.zero,E.const o]
def scalar (a : E) (p : Poly) : Poly := p.map (E.prod a)
def const (a : G) (p : Poly) : Poly := p.map (E.scale a)
def int (a : ℤ) := const (a,0)
def add : Poly → Poly → Poly
  | [],p => p
  | p,[] => p
  | x::xs,y::ys => E.plus x y :: add xs ys
def sub (p q : Poly) := add p (q.map E.neg)
def mul : Poly → Poly → Poly
  | [],_ => []
  | a::as',q => add (scalar a q) (E.zero :: mul as' q)
def sq (p : Poly) := mul p p
def cube (p : Poly) := mul (sq p) p
def prod (p : List Poly) := p.foldl mul one
def clean (p : Poly) := (p.reverse.dropWhile (· == E.zero)).reverse
def content (p : Poly) : ℕ :=
  p.foldl (fun g x => (((g.gcd x.1.1.natAbs).gcd x.1.2.natAbs).gcd x.2.1.natAbs).gcd
    x.2.2.natAbs) 0
def reduce (p : Poly) : Poly :=
  let q := clean p
  let d : ℤ := content q
  if d==0 || d==1 then q else
  q.map fun x => ((x.1.1/d,x.1.2/d),(x.2.1/d,x.2.2/d))

def cancel (p q : Poly) : Poly :=
  let a := p.getLast?.getD E.zero
  let b := q.getLast?.getD E.zero
  let r := List.replicate (p.length-q.length) E.zero ++ q
  reduce (sub (scalar b p) (scalar a r))

/-- A failed fuel check returns the zero polynomial, which is never accepted
as a valid certificate of exclusion. -/
def common : ℕ → Poly → Poly → Poly
  | 0,_,_ => []
  | _+1,[],q => q
  | _+1,p,[] => p
  | k+1,p,q => if p.length < q.length then common k p (cancel q p)
                         else common k (cancel p q) q

def gcd (p q : Poly) : Poly := common (p.length+q.length+2) (reduce p) (reduce q)

def rem : ℕ → Poly → Poly → Poly
  | 0,_,_ => one
  | n+1,p,q => if p.length < q.length then p else rem n (cancel p q) q

def saturated (p nz : Poly) : Bool :=
  if p.isEmpty then false else if p.length==1 then true else
    let r := reduce nz
    let s := rem (r.length+1) r p
    let f := fun a => let m := mul a s; rem (m.length+1) (reduce m) p
    (Nat.repeat f (p.length-1) one).isEmpty

def verify (qs : List Poly) (nz : Poly) : Bool :=
  (clean nz).isEmpty || saturated (qs.foldl gcd []) nz

def disc2 (a b c : Poly) := sub (sq b) (int 4 (mul a c))
def disc3 (a b c d : Poly) :=
  add (sub (sub (sub (mul (sq b) (sq c)) (int 4 (mul a (cube c))))
     (int 4 (mul d (cube b)))) (int 27 (sq (mul a d)))) (int 18 (prod [a,b,c,d]))

end Poly

/-- Forms in U,V with coefficients in the parameter ring. -/
abbrev Binary := List Poly
namespace Binary
def markForm (i : ℕ) : Binary := [[E.const (mark i).2],[E.const (Conics.neg (mark i).1)]]
def const (a : G) (p : Binary) := p.map (Poly.const a)
def add : Binary → Binary → Binary
  | [],p => p
  | p,[] => p
  | x::xs,y::ys => Poly.add x y :: add xs ys
def scalar (a : Poly) (p : Binary) : Binary := p.map (Poly.mul a)
def mul : Binary → Binary → Binary
  | [],_ => []
  | a::as',q => add (scalar a q) ([] :: mul as' q)
def sq (x : Binary) := mul x x
def combination (p q : Binary) (a b j : ℕ) :=
  add (const (vr j b) p) (const (vr a j) q)
def divMark (j : ℕ) (f : Binary) : Binary :=
  if j==4 then (f.drop 1).map (Poly.int (-1)) else
    ((f.dropLast.scanl (fun c t => Poly.add t (Poly.const (Graphs.xy j) c)) []).drop 1)
def disc : Binary → Poly
  | [a,b,c] => Poly.disc2 a b c
  | [a,b,c,d] => Poly.disc3 a b c d
  | _ => []
def lineAt (p : Binary) (i : ℕ) : Poly :=
  Poly.add (Poly.const (mark i).1 (p[0]?.getD [])) (Poly.const (mark i).2 (p[1]?.getD []))
def quadAt (p : Binary) (i : ℕ) : Poly :=
  Poly.add (Poly.const (mark i).1 (lineAt p i)) (Poly.const (mark i).2 (lineAt (p.drop 1) i))

def interpolate (j k : ℕ) (x y : Poly) :=
  add (scalar x (markForm k)) (scalar y (markForm j))
def lagrange (i j k : ℕ) :=
  const (Graphs.mul (inv2 i j) (inv2 i k)) (mul (markForm j) (markForm k))

end Binary
end D19.Higher
