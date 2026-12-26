import D19.ChowFamily

/-! Galois-invariant classes of canonical degree eight. We test an incidence
parity word against its inertia translates before taking orbits. -/
namespace D19.Octic
open Picard Canonical

/-- Translation of node signs. The index of a given coset is determined
by the least integer representative modulo its own inertia. -/
def signMap (g : ℕ) := Picard.nodes.map fun (j,l) =>
  Picard.nodes.idxOf (j,rep (g ^^^ l) (inertia j))

def pull (perm : List ℕ) (w : ℕ) : ℕ :=
  perm.foldr (fun i x => 2*x + if w.testBit i then 1 else 0) 0

def shift (g w : ℕ) := pull (signMap g) w

def swap (m g : ℕ) : ℕ := (List.range 4).foldl
  (fun x i => if g.testBit i then x+2^(i ^^^ m) else x) 0

def reflect (m q : ℕ) :=
  let perm := Picard.nodes.map fun (j,l) =>
    let k := if j=4 then 4 else j ^^^ m
    Picard.nodes.idxOf (k,rep (swap m l) (inertia k))
  pull perm q

def galoisMap := Picard.nodes.map fun (j,l) =>
  let k := if j<4 then inertia (3-j) else 0
  Picard.nodes.idxOf (j,rep (k ^^^ l) (inertia j))

def tail (x y : ℤ) : List ℤ := [0,0,0,0,x,y]
def lin (ps : List Row) (t : List ℤ) :=
  ps.foldl (fun (p : Row × Bool) v =>
    (reduce v p.1, p.2 && lead p.1 % lead v == 0)) (((0,4::4::t):Row),true)

def count (n : ℕ) := (List.range 8).foldl
  (fun k i => if n.testBit i then k+1 else k) 0

def bad (t : List ℤ) (w : ℕ) : List ℕ :=
  (List.range 5).filter fun j =>
    let v := inertia j
    (bits (w &&& shift v w) : ℤ) + dot t (action v t) > 2*(count (w >>> (8*j)) : ℤ)

def allowed (w : ℕ) (b : List ℕ) : Bool :=
  match b with
  | [] => w==0
  | [j] =>
    let w' := if j=4 then w else reflect j w
    let targets := if j=4 then [0x003c5a5a66] else [0x3cc30ff000,0x3c3c0f0f00]
    bits w == 16 && shift (inertia j) w == w &&
      (List.range 16).any fun g => targets.contains (shift g w')
  | _ => false

def report (x y : ℤ) : ℕ × ℕ × ℕ × Bool :=
  let d := split 8 rows
  let t := tail x y
  let l := lin d.1 t
  let gal := galoisMap
  let ws := ((code d.2).map fun m => m ^^^ l.1.1).filter fun p => pull gal p == p
  let checks := lifts.map fun r => ((rational r).1,(4-dot t (coeff r)).toNat)
  let first := ws.filter fun p =>
    checks.all fun (r,c) => DegreeSix.weightLE (p &&& r) c
  let last := (first.map fun p => (p,bad t p)).filter fun a => a.2.length ≤ 1
  (ws.length,first.length,last.length,l.2 && last.all fun a => allowed a.1 a.2)

set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem A : report 0 0=(128,79,37,true) := by decide +kernel
theorem B : report (-2) 0=(128,0,0,true) := by decide +kernel
theorem C : report 0 (-2)=(128,16,0,true) := by decide +kernel
theorem D : report (-2) 2=(128,0,0,true) := by decide +kernel
theorem E : report (-2) (-2)=(128,0,0,true) := by decide +kernel

theorem parity_min (q : ℕ) :
    (q%2:ℕ)*(q%2)+2*q ≤ q*q+2*(q%2) := by
  have h := Nat.mod_lt q (show 0<2 by decide)
  by_cases hq : q<2
  · interval_cases q <;> decide
  · have := Nat.mul_le_mul_right q (show 2≤q by omega)
    have e : q%2=0 ∨ q%2=1 := by omega
    rcases e with e|e <;> rw [e] <;> omega

theorem inertia {j I C t n : ℤ} (intersection : 2*I=16-C-t)
    (fixed : 8-n≤I) (parity : j≤C-2*n) : j+t≤0 := by omega

theorem branch8 {h g : ℤ} (hh : 0≤h) (rh : RH g h 2 8) : 3≤g := by
  unfold RH at rh
  omega

theorem branch6 {b g : ℤ} (hb : 5≤b) (rh : RH g 0 8 b) : 3≤g := by
  unfold RH at rh
  omega

end D19.Octic
