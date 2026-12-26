import D19.Complement

/-! The finite intersection and integral index calculations for the geometric
Picard group. The geometry of the divisor classes and the topological
interpretation of the complement ranks are explained in the paper. -/

namespace D19.Picard

def points (p : ℕ) :=
  1 + ((List.range p).map fun x => ((List.range p).filter fun y =>
    (y*y) % p == (x*x*x+150*x+2500) % p).length).sum

def masks : List ℕ := [1,2,4,8,15]

def bits (x : ℕ) := ((List.range 40).filter fun i => x.testBit i).length

def χ (y g : ℕ) : ℤ :=
  if (bits (y &&& g)) % 2 == 0 then 1 else -1

def elliptic := ((List.range 16).filter fun y =>
  (masks.filter fun x => χ y x == -1).length == 4)

def inertia (j : ℕ) := masks[j]?.getD 0
def stab (k : ℕ) : ℕ := [6,9,15][k]?.getD 0

def rep (g v : ℕ) := min g (g ^^^ v)
def representatives (v : ℕ) := (List.range 16).filter fun g => g == rep g v

abbrev Label := ℕ × ℕ
def nodes := (List.range 5).flatMap fun j => (representatives (inertia j)).map (j,·)
def lifts := (List.range 3).flatMap fun k => (representatives (stab k)).map (k,·)

def offset (k j : ℕ) : Option ℕ :=
  match k,j with
  | 0,0 | 0,3 | 1,1 | 1,2 | 2,1 | 2,3 => some 0
  | 0,4 | 2,2 => some 8
  | 1,4 | 2,0 => some 2
  | _,_ => none

def hit (r e : Label) : Bool :=
  match offset r.1 e.1 with
  | none => false
  | some a => [0,stab r.1].any fun u => e.2 == rep (r.2 ^^^ u ^^^ a) (inertia e.1)

def sideHit (h : ℕ) (e : Label) : Bool :=
  let x := e.2 ^^^ h
  match e.1 with
  | 0 => x &&& 2 != 0
  | 1 => x &&& 1 == 0
  | 4 => x &&& 3 == 0 || x &&& 3 == 3
  | _ => false

def intersection (r q : Label) : ℤ :=
  let d := r.2 ^^^ q.2
  if r.1 == q.1 then
    if d == 0 then -4
    else if r.1 != 2 && rep (d ^^^ (if r.1==0 then 2 else 1)) (stab r.1) == 0
      then 2 else 0
  else if r.1 == 2 || q.1 == 2 then 0
  else if [0,6,9,15].contains d then 1 else 0

def coeff (r : Label) : List ℤ :=
  let g := r.2
  match r.1 with
  | 0 => [χ 14 g,0,0,χ 7 g,χ 15 g,0]
  | 1 => [0,χ 13 g,χ 11 g,0,-χ 15 g,0]
  | _ => [0,0,0,0,0,χ 15 g]

/-- Bit mask of the node intersection parities. -/
def indicator (f : Label → Bool) :=
  nodes.foldr (fun e z => 2*z + (if f e then 1 else 0)) (0 : ℕ)

abbrev Row := ℕ × List ℤ
def rational (r : Label) : Row := (indicator (hit r), 1::1::coeff r)
def marked (j : ℕ) (u : Bool) : Row :=
  (indicator (fun e => e.1 == j), (if u then [4,0] else [0,4]) ++ List.replicate 6 0)
def side (h : ℕ) : Row := (indicator (sideHit h), [2,2] ++ List.replicate 6 0)
def rows : List Row := (lifts.map rational) ++
  ((List.range 5).flatMap fun j => [marked j true, marked j false]) ++
  (List.range 4).map side

def dot (r q : List ℤ) := (r.zipWith (· * ·) q).sum
def graphGram : Bool := lifts.all fun r => lifts.all fun q =>
  2*intersection r q == 1-(bits ((rational r).1 &&& (rational q).1) : ℤ) -
    dot (coeff r) (coeff q)

def congruences (v : Row) : Bool :=
  match v.2 with
  | [b,a,x,y,z,w,t,s] =>
    (a-b)%4 == 0 && [x-w,y-z,x+y-t,a-t-s].all (fun j => j%2 == 0)
  | _ => false

def lead (r : Row) := r.2.headD 0
def pivot (rs : List Row) : Row :=
  rs.foldl (fun p x =>
    if lead p == 0 || (lead x != 0 && (lead x).natAbs < (lead p).natAbs)
      then x else p) (0,[])

def reduce (p x : Row) : Row :=
  let m := lead x / lead p
  ((if m%2 == 0 then x.1 else x.1 ^^^ p.1),
    x.2.tail.zipWith (fun a b => a-m*b) p.2.tail)

/-- A pivot row is reduced to zero and retained as a zero row.
Failure of a divisibility check is visible as the empty result. -/
def eliminate : ℕ → List Row → List ℤ × ℕ
  | 0, rs => ([], Complement.rank (rs.map Prod.fst))
  | n+1, rs =>
    let p := pivot rs
    if lead p == 0 || rs.any (fun x => lead x % lead p != 0) then ([],0)
    else
      let outcome := eliminate n (rs.map (reduce p))
      (lead p :: outcome.1, outcome.2)

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem traces :
    points 7 = 12 ∧ points 11 = 10 ∧
    ((-4 : ℤ)^2-4*7= -12) ∧ ((2 : ℤ)^2-4*11= -40) ∧
    (1728*4*150^3 = 128*(4*150^3+27*2500^2) : Prop) ∧
    elliptic = [7,11,13,14,15] ∧ 40+2+4+2=48 ∧ 8+4*4+1+2=27 := by decide +kernel

theorem pairing : graphGram = true := by decide +kernel

theorem reduction : eliminate 8 rows = ([1,-4,-1,-1,-2,-2,-2,-2],9) := by decide +kernel

theorem parity :
    nodes.length=40 ∧ lifts.length=24 ∧ rows.length=38 ∧
    rows.all congruences = true ∧
    (List.range 4).all (fun g => bits (side g).1 == 12) = true := by decide +kernel

def Certified : Prop :=
  points 7 = 12 ∧ points 11 = 10 ∧ elliptic = [7,11,13,14,15] ∧
  graphGram = true ∧ eliminate 8 rows = ([1,-4,-1,-1,-2,-2,-2,-2],9) ∧
  rows.all congruences = true ∧
  4*2^4 * 2^(40-9) = 2^37 ∧
  2^40*16^2 * (2^37)^2 = (2^6 * (2^40*8^2)^2) * 2^24 ∧
  Complement.rank (Complement.columns [0])+
    Complement.rank (Complement.columns [1,2,4,8])+
    Complement.rank (Complement.columns [3,5,6,9,10,12])+
    Complement.rank (Complement.columns [7,11,13,14])=192

theorem certified : Certified := by
  refine ⟨traces.1,traces.2.1,traces.2.2.2.2.2.1,pairing,reduction,
    parity.2.2.2.1,by decide,by decide,?_⟩
  rw [Complement.first,Complement.second,Complement.third,Complement.fourth]

/-- The adjunction identity in the lattice, allowing singular curves. -/
theorem identity {a b k c q t g δ : ℤ}
    (hK : 2*k=a+b) (hC : 8*c = a*b-4*(q+t))
    (hAdj : c+k = 2*(g+δ)-2) :
    4*(q+t+4*δ) = a*b+4*(a+b+4-4*g) := by omega

theorem even_degree {a b k : ℤ} (h : 2*k=a+b) (h₁ : 2 ∣ b)
    (h₂ : 8 ∣ a-b) : 2 ∣ k := by omega

end D19.Picard
