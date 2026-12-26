import D19.Binary

/-! Cubics with four matches and all quartics. The two linear forms or
one linear and one quadratic form reduce the problem to a single parameter. -/
namespace D19.Higher
open Conics (Mask)
open Binary

def cubicFour (one : List ℕ) (a b u w : ℕ) (sign : Bool) : Bool :=
  let ratio := fun i => E.prod (eta2 i a) (bar (eta2 i b))
  let L := interpolate u w [ratio u] [E.zero,toggle sign (ratio w)]
  let R := interpolate u w (Poly.int 4 Poly.one) (Poly.int 4 Poly.param)
  let X := mul (markForm a) (sq L)
  let Y := mul (markForm b) (sq R)
  let tests := (one.filter fun i => i != a && i != b).map fun i =>
    let Z := Binary.combination X Y a b i
    disc (if i==u || i==w then divMark i Z else Z)
  let det := Poly.sub (Poly.mul (lineAt L u) (lineAt R w)) (Poly.mul (lineAt R u) (lineAt L w))
  let nz := Poly.prod [Poly.param,lineAt L b,lineAt R a,det]
  Poly.verify tests nz

def fourCheck (g : Mask) : Bool :=
  let indices := g.2.2.map Prod.fst
  (g.2.2.all fun i => i.1==i.2) &&
  match indices.filter (fun j => g.2.1.contains j) with
  | a::b::_ =>
    match indices.filter (fun j => j != a && j != b) with
    | [u,w] => [false,true].all (cubicFour g.2.1 a b u w)
    | _ => false
  | _ => false

def quartic (a b u w t : ℕ) (s r : Bool) : Bool :=
  let κ := fun i => E.prod (bar (eta2 i b)) (normRt i a)
  let H := interpolate u w Poly.one Poly.param
  let L := const (8,0) H
  let term := fun i j k e =>
    scalar (Poly.scalar (toggle e (κ i)) (lineAt H i)) (lagrange i j k)
  let R := add (add (term u w t false) (term w u t s)) (term t u w r)
  let F := sq R
  let G := mul (mul (markForm a) (markForm b)) (sq L)
  let tests := [u,w,t].map (fun i => disc (divMark i (Binary.combination F G a b i)))
  let det := match L,R with
    | [x,y],[a₀,b₀,c₀] => Poly.add (Poly.sub (Poly.mul a₀ (Poly.sq y)) (Poly.prod [x,y,b₀]))
                                      (Poly.mul c₀ (Poly.sq x))
    | _,_ => Poly.one
  let nz := Poly.prod (det :: (Graphs.indices.map (quadAt R)))
  Poly.verify tests nz

def quarticCheck (m : Mask) : Bool :=
  match m.2.1,m.2.2.filter (fun p => p.1 != p.2) with
  | [a],[(a',b)] => a==a' &&
    match Graphs.indices.filter (fun j => j != a && j != b) with
    | [u,w,t] => [false,true].all (fun s => [false,true].all (quartic a b u w t s))
    | _ => false
  | _,_ => false

end D19.Higher
