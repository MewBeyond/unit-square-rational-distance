import D19.BiLinear

/-! For four marked branch values, normalize both projections by a shared
hit. Coordinates U,V here are FOUR times the normalized values. -/
namespace D19.Biquadratic
open Graphs (G sub mul conjG)
open Higher (br inv2 Poly T E Algebra)
open Conics (Mask z o add sq four Vec)

def norm4 (a b i j : ℕ) : G :=
  mul (mul (br j a) (br i b)) (mul (inv2 j b) (inv2 i a))

/-- Coefficients in increasing powers of lambda, multiplied by 256. -/
def relation (u v : G) : Vec :=
  let s := four (sub v u)
  let t := sub (mul u v) (16,0)
  [sq s,sub (mul (2,0) (mul s t)) (mul (16,0) (mul u (sq (sub v (4,0))))),sq t]

def conditions (M : Mask) : List Vec :=
  match M, duplicate M with
  | ([a,b],[c,d],h),some (i,j) =>
    (h.filter (· != (i,j))).map fun p =>
      relation (norm4 a b i p.1) (conjG (norm4 c d j p.2))
  | _,_ => []

def discard (M : Mask) : Bool :=
  let qs := (conditions M).map fun v => v.map E.const
  Poly.verify qs (Poly.mul Poly.param (Poly.sub Poly.param Poly.one))

def doubles := masks22.filter fun w => (duplicate w.1).isSome
def singles := masks22.filter fun w => (duplicate w.1).isNone
def surviving := doubles.filter fun w => !(discard w.1)

abbrev Hit := ℕ × ℕ
def corner (h : List Hit) : Option (ℕ × ℕ × ℕ × ℕ) := do
  let (i,j) ← h.find? (fun p => (h.map Prod.fst).count p.1 == 2 &&
                                 (h.map Prod.snd).count p.2 == 2)
  let (_,k) ← h.find? (fun p => p.1 == i && p.2 != j)
  let (l,_) ← h.find? (fun p => p.2 == j && p.1 != i)
  return (i,j,k,l)

/-- The first two formal roots are 2q and 2r. The signed minors for
(1,1), (-1,r), (q,-1) are each scaled by four. -/
def residual (r : Algebra) (u v : G) : T :=
  let m := T.times r
  let s := fun f => m f f
  let i := fun a b c =>
    T.minus (T.plus (T.plus (T.scale (2*a,0) T.X) (T.scale (2*b,0) T.Y))
      (T.const (4*c,0))) (m T.X T.Y)
  let a := i 1 1 3
  let b := i 1 (-3) (-1)
  let c := i (-3) 1 (-1)
  let d := T.plus (i 1 1 (-1)) (T.scale (4,0) (m T.X T.Y))
  let left := T.scale v (T.plus (T.scale u (s a)) (T.scale (4,0) (s c)))
  let right := T.plus (T.scale (four u) (s b)) (T.scale (16,0) (s d))
  let mid := T.minus (T.scale v (m a c)) (T.scale (4,0) (m b d))
  T.minus (s (T.minus left right)) (T.scale (mul (16,0) u) (s mid))

def simple (M : Mask) : Bool :=
  match M,corner M.2.2 with
  | ([a,b],[c,d],h),some (i,j,k,l) =>
    let u := norm4 a b i
    let v := fun e => conjG (norm4 c d j e)
    let r := (u l,v k)
    let rest := h.filter (fun p => p != (i,j) && p != (i,k) && p != (l,j))
    T.ideal r (rest.map (fun p => residual r (u p.1) (v p.2))) (T.const o)
  | _,_ => false

def answer : Batch := [
  (([0,1],[0,1],[(2,2),(3,3),(4,4),(4,4)]),4),
  (([0,3],[0,3],[(1,1),(2,2),(4,4),(4,4)]),2),
  (([0,4],[0,4],[(1,1),(2,2),(3,3),(3,3)]),4)]

def roots : List (List Vec) := [
  [[(-256,0),(256,0),(64,0)],[(-1024,0),(1024,0),(256,0)]],
  [[(-1024,0),(2048,0),z],[(-1024,0),(2048,0),z]],
  [[(-256,0),(256,0),(64,0)],[(-256,0),(256,0),(64,0)]]]

end D19.Biquadratic
