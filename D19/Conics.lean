import D19.Masks

/-! Fraction-free elimination on six coefficients over Z[i]. Every finite
comparison below reduces in the kernel. No external decision procedure. -/
namespace D19.Conics
open Graphs (G sub mul conjG xy)

def z : G := (0,0)
def o : G := (1,0)
def add (a b : G) : G := (a.1+b.1,a.2+b.2)
def neg (a : G) := sub z a
def sq (a : G) := mul a a
def four (a : G) := mul (4,0) a
def delta (a b c : G) := sub (sq b) (four (mul a c))
abbrev Vec := List G
def dot (a b : Vec) := (a.zipWith mul b).foldl add z

def unitBasis (n : ℕ) : List Vec :=
  (List.range n).map (fun i => (List.range n).map (fun j => if i==j then o else z))

/-- For v with row v nonzero, replace w by (row v)w - (row w)v. -/
def restrictRow (r : Vec) : List Vec → List Vec
  | [] => []
  | v::vs =>
    let a := dot r v
    if a==z then v::restrictRow r vs
    else vs.map (fun w =>
      let b := dot r w
      w.zipWith (fun x y => sub (mul a x) (mul b y)) v)

def kernel (n : ℕ) (rows : List Vec) :=
  rows.foldl (fun vs r => restrictRow r vs) (unitBasis n)

def val (v : Vec) (i : ℕ) := v[i]?.getD z

/-- Restrict a quadratic to the binary pencil spanned by v,w and multiply
it by each pencil coordinate. These are the two cubic coefficient rows. -/
def cubics (v w : Vec) (q : Vec → G) : List Vec :=
  let a := q v
  let c := q w
  let b := sub (sub (q (v.zipWith add w)) a) c
  [[a,b,c,z],[z,a,b,c]]

def excluded (rows : List Vec) (qs : List (Vec → G)) (det : Vec → G) : Bool :=
  match kernel 6 rows with
  | [] => true
  | [v] => qs.any (fun q => q v != z) || det v == z
  | [v,w] => (kernel 4 (qs.flatMap (cubics v w))).isEmpty
  | _ => false

def ordinRow (i j : ℕ) : Vec :=
  let a := xy i
  let b := conjG (xy j)
  [sq a,mul a b,sq b,a,b,o]
def ordinD (i : ℕ) (flip : Bool) (v : Vec) : G :=
  let u := if flip then conjG (xy i) else xy i
  let a := if flip then val v 2 else val v 0
  let c := if flip then val v 0 else val v 2
  let d := if flip then val v 4 else val v 3
  let e := if flip then val v 3 else val v 4
  delta c (add (mul (val v 1) u) e) (add (mul (add (mul a u) d) u) (val v 5))
def ordinDet (v : Vec) : G :=
  let a := val v 0
  let b := val v 1
  let c := val v 2
  let d := val v 3
  let e := val v 4
  let f := val v 5
  sub (add (four (mul a (mul c f))) (mul b (mul d e)))
    (add (mul a (sq e)) (add (mul c (sq d)) (mul f (sq b))))

def ordinCheck (M : Mask) : Bool :=
  excluded (M.2.2.map (fun p => ordinRow p.1 p.2))
    (M.1.map (fun i => ordinD i false) ++ M.2.1.map (fun j => ordinD j true)) ordinDet

def graphRow (i j : ℕ) : Vec :=
  let u := xy i
  let v := if j == 4 then o else conjG (xy j)
  let l := if i==4 then [o,z,z] else [sq u,u,o]
  (if j==4 then [z,z,z] else l) ++ l.map (fun a => neg (mul v a))
def graphD (j : ℕ) (v : Vec) : G :=
  let q := fun i => if j==4 then val v (i+3)
               else sub (val v i) (mul (conjG (xy j)) (val v (i+3)))
  delta (q 0) (q 1) (q 2)
def graphRes (v : Vec) : G :=
  let det := fun i j => sub (mul (val v i) (val v (j+3))) (mul (val v j) (val v (i+3)))
  sub (sq (det 0 2)) (mul (det 0 1) (det 1 2))
def graphCheck (M : Mask) : Bool :=
  excluded (M.2.2.map (fun p => graphRow p.1 p.2)) (M.2.1.map graphD) graphRes

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_exclusions : ordinaryReps.all (fun w => ordinCheck w.1) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem graph_exclusions : graphReps.all (fun w => graphCheck w.1) = true := by decide

end D19.Conics
