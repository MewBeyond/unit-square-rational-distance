import D19.Fundamental

/-! Mod-two certificate for the complement. Bits encode the squarefree
basis of F₂[G] and the component of the presentation boundary vector.
All reductions use kernel evaluation on natural numbers. -/
namespace D19.Complement

def insertPivot (z : ℕ) : List ℕ → List ℕ
  | [] => [z]
  | x::xs => if x < z then z::x::xs else x::insertPivot z xs

def update (p : List ℕ) (z : ℕ) :=
  let w := p.foldl (fun a x => min a (a ^^^ x)) z
  if w == 0 then p else insertPivot w p

def rank (rows : List ℕ) := (rows.foldl update []).length

def V (j : ℕ) : ℕ := [1,4,2,8][j]?.getD 0
def W (j : ℕ) : ℕ := [1,2,4,8][j]?.getD 0

/-- Linking numbers for a fixed puncture k and a moving puncture i.
Only these mixed pairs give a nonzero linear term. -/
def link (j k i : ℕ) : Bool :=
  if k ≥ 4 || i < 4 then false else
  match i with
  | 4 => j==k
  | 5 => j==3-k
  | 6 => j==4 || (j<4 && k==[0,2,1,3][j]?.getD 5)
  | _ => (j,k)==(0,0) || (j,k)==(1,2) || (j,k)==(5,1) || (j,k)==(6,3)

/-- Multiply the boundary coefficient x_bit in position i by the squarefree
monomial with mask t. A repeated variable gives zero. -/
def term (t i bit : ℕ) : ℕ :=
  if bit==0 || t &&& bit != 0 then 0 else 1 <<< (16*i+bit+t)

def row (t j k : ℕ) : ℕ :=
  let start := term t (8+j) (V k) ^^^ term t k (W j)
  (List.range 8).foldl (fun x i =>
    if link j (min k i) (max k i) then x ^^^ term t i (V k) ^^^ term t k (V i)
    else x) start

def columns (masks : List ℕ) :=
  masks.flatMap fun t => (List.range 7).flatMap fun j => (List.range 8).map (row t j)

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option Elab.async false
theorem first : rank (columns [0])=33 := by decide +kernel
theorem second : rank (columns [1,2,4,8])=85 := by decide +kernel
theorem third : rank (columns [3,5,6,9,10,12])=59 := by decide +kernel
theorem fourth : rank (columns [7,11,13,14])=15 := by decide +kernel

theorem saturation_rank :
    40+10+24+4+3=81 ∧ 81-48=33 ∧
    15*16-(16-1)-(81-48) =
      rank (columns [0])+rank (columns [1,2,4,8])+rank (columns [3,5,6,9,10,12])+
        rank (columns [7,11,13,14]) ∧ 33+85+59+15=192 := by
  rw [first,second,third,fourth]
  decide

end D19.Complement
