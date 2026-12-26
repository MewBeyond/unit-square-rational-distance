import D19.Canonical

/-! Degree six. The finite search uses only integral parity of node
coordinates and nonnegative intersection with the 24 rational conics. -/
namespace D19.DegreeSix
open Picard Canonical

def small : List ℤ := [-3,-2,-1,0,1,2,3]
def block (w : ℤ) : List (ℤ × ℤ) :=
  (small.flatMap fun a => small.map (a,·)).filter fun (a,b) =>
    a.natAbs+b.natAbs+w.natAbs≤3 && (a-b)%2==0

def options6 :=
  small.flatMap fun y => (block y).flatMap fun (a,d) =>
    (block y).flatMap fun (b,c) =>
      (small.filter fun z => (a+b-y)%2==0 && (3-y-z)%2==0).map (fun z => [a,b,c,d,y,z])

def representatives6 := options6.filter fun t =>
  (List.range 15).all fun g => decide (t ≤ action (g+1) t)

def weightLE (w : ℕ) (bound : ℕ) : Bool :=
  match bound with
  | 0 => w==0
  | b+1 => w==0 || weightLE (w &&& (w-1)) b

def cuts (t : List ℤ) := lifts.map fun r =>
  ((rational r).1,(3-dot (coeff r) t).toNat)

def matching (ps : List Row) (ws : List ℕ) (t : List ℤ) : List (List ℤ × ℕ) :=
  let data := ps.foldl (fun (p : Row × Bool) v =>
    (reduce v p.1, p.2 && lead p.1 % lead v == 0)) (((0,3::3::t):Row),true)
  if !data.2 then [(t,0)] else
    let rules := cuts t
    let shift := data.1.1
    let out := ws.filter fun w =>
      rules.all fun (m,b) => weightLE ((w ^^^ shift) &&& m) b
    out.map (fun w => (t,w ^^^ shift))

def selected (start : ℕ) :=
  let d := split 8 rows
  let ws := code d.2
  ((representatives6.drop start).take 11).flatMap (matching d.1 ws)

set_option maxHeartbeats 9000000
set_option maxRecDepth 15000
set_option Elab.async false

theorem sizes : options6.length=412 ∧ representatives6.length=44 := by decide +kernel

theorem a : selected 0=[] := by decide +kernel
theorem b : selected 11=[([-1,0,0,-1,-1,0],0x8241000009),
    ([0,-1,-1,0,-1,0],0x2800484800)] := by decide +kernel
theorem c : selected 22=[] := by decide +kernel
theorem d : selected 33=[] := by decide +kernel

def answer : List (List ℤ × ℕ) :=
  [([-1,0,0,-1,-1,0],0x8241000009),([0,-1,-1,0,-1,0],0x2800484800)]

theorem check : selected 0 ++ selected 11 ++ selected 22 ++ selected 33 = answer := by
  rw [a,b,c,d]
  rfl

theorem conics :
    answer=[((coeff (0,0)).map Neg.neg,(rational (0,0)).1),
      ((coeff (1,7)).map Neg.neg,(rational (1,7)).1)] := by decide +kernel

/-- The bound for a curve with trivial stabilizer and one projection
of degree two. n is the total contact with the forty exceptional curves. -/
theorem imbalance {b s n m g δ : ℤ} (defect : 0≤δ) (q : n≤m) (cap : n≤10)
    (visits : b+4-4*g≤n) (adj : 4*(m+s+4*δ)=2*b+4*(2+b+4-4*g))
    (fixed : 5*(8+4*b-2*b)≤4*n+12*s) : b≤6 := by omega

end D19.DegreeSix
