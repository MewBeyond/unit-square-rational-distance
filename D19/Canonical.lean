import D19.Sextic

/-! Incidence constraints for curves of canonical degree four. -/
namespace D19.Canonical
open Picard

/-- Any nontrivial sign translate has nonnegative intersection with a
curve with trivial sign stabilizer. For a single inertia element the
fixed marked divisors contribute an additional lower bound. -/
theorem fixed_inequality {n s u m J : ℤ} (q : n ≤ m)
    (form : 2*J=4-m+s-2*u) (fixed : 4-n ≤ J) (cap : n≤4) :
    4+2*u≤n+s ∧ 2*u≤s := by omega

theorem nonzero {n₀ n₁ n₂ n₃ n₄ s u v x y z : ℤ}
    (sum : n₀+n₁+n₂+n₃+n₄+s≤16)
    (total : s=u+v+x+y+z)
    (f₀ : 4+2*u≤n₀+s) (f₁ : 4+2*v≤n₁+s) (f₂ : 4+2*x≤n₂+s)
    (f₃ : 4+2*y≤n₃+s) (f₄ : 4+2*z≤n₄+s) : 0<s := by omega

def characters : List ℕ := [14,13,11,7,15,15]
def action (g : ℕ) (t : List ℤ) := characters.zipWith (fun x v => χ x g * v) t

def pairs (w : ℤ) : List (ℤ × ℤ) :=
  let xs : List ℤ := [-2,-1,0,1,2]
  (xs.flatMap fun x => xs.map (x,·)).filter fun (i,j) =>
    i.natAbs+j.natAbs+w.natAbs≤2 && (i-j)%2==0

def options : List (List ℤ) :=
  let xs : List ℤ := [-2,-1,0,1,2]
  xs.flatMap fun y => (pairs y).flatMap fun (a,d) =>
    (pairs y).flatMap fun (b,c) =>
      (xs.filter fun z => (a+b-y)%2==0 && (y+z)%2==0).map (fun z => [a,b,c,d,y,z])

def test (t : List ℤ) : Bool :=
  match t with
  | [a,b,c,d,e,f] =>
    let u := [a*a,b*b,c*c,d*d,e*e+f*f]
    let s := u.sum
    s > 0 && u.all (fun z => 2*z≤s) &&
      (List.range 15).all (fun g => dot t (action (g+1) t) ≤ 4)
  | _ => false

def normal (r : ℤ) : List ℤ := [-1,-1,-1,-1,0,r]
def signs : List ℤ := [-2,0,2]
def normalized (t : List ℤ) : Bool :=
  (List.range 16).any fun g => signs.any fun r => action g t == normal r

/-- Return pivot rows, then a binary basis of the residual node rows. -/
def split : ℕ → List Row → List Row × List ℕ
  | 0, rs => ([], (rs.map Prod.fst).foldl Complement.update [])
  | n+1, rs =>
    let p := pivot rs
    let result := split n (rs.map (reduce p))
    (p :: result.1, result.2)

def code (basis : List ℕ) := basis.foldl (fun ws x =>
  ws ++ ws.map (fun w => w ^^^ x)) [0]

def forbid := lifts.foldl (fun w r =>
  if r.1 != 2 && dot (normal 0) (coeff r) == 2 then w ||| (rational r).1 else w) 0

def incidence (ps : List Row) (ws : List ℕ) (r : ℤ) : List ℕ :=
  let init : Row := (0,2::2::normal r)
  let result := ps.foldl (fun (t : Row × Bool) p =>
    (reduce p t.1, t.2 && lead t.1 % lead p == 0)) (init,true)
  if !result.2 then [1] else
    (ws.map (fun w => w ^^^ result.1.1)).filter (fun w => w &&& forbid == 0)

def cases4 :=
  let d := split 8 rows
  let ws := code d.2
  signs.map (incidence d.1 ws)

def rationalParity (x : Row) : Bool :=
  let flip := [0,1,4,5].foldl (fun a j => a + if x.1.testBit j then 1 else 0) (0 : ℤ)
  (flip + x.2[1]?.getD 0 + x.2[3]?.getD 0)%2 == 0

theorem degree_over_rat {a b t f g : ℤ} (h : b=a) (ht : t=0)
    (cong : (f+f+g+g+a+t)%2=0) : 4 ∣ a+b := by omega

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option Elab.async false

theorem choices :
    (options.filter test).length=48 ∧ (options.filter test).all normalized=true := by
  decide +kernel

theorem forced : cases4 = [[],[0x28484860],[]] := by decide +kernel

theorem galois : rows.all rationalParity = true := by decide +kernel

theorem indices :
    ((List.range 40).filter (fun i => (0x28484860 : ℕ).testBit i))=[5,6,11,14,19,22,27,29] := by
  decide +kernel

def Certified : Prop :=
  (options.filter test).length=48 ∧ (options.filter test).all normalized=true ∧
    cases4=[[],[0x28484860],[]] ∧ rows.all rationalParity = true ∧
    64+16=80 ∧ 10+(4+2+4)*4=50 ∧
    ∀ x y a b c d : ℚ, raw x y a b c d 1 → Sextic.equation x y=0 → False

theorem certified : Certified := ⟨choices.1,choices.2,forced,galois,by decide,by decide,
  fun _ _ _ _ _ _ => Sextic.no_rational⟩

end D19.Canonical
