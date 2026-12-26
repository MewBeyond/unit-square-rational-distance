import D19.BiMasks

/-! Incidence bounds for the two double covers. Each grid entry uses two
binary digits to retain multiplicities. Orbit minima distinguish orbits. -/
namespace D19.Biquadratic
open Conics (Mask rename perms weight)
abbrev Batch := List (Mask × ℕ)

def duplicate (M : Mask) := M.2.2.find? fun p => M.2.2.count p == 2

def valid (a b : ℕ) (M : Mask) : Bool :=
  let x := M.1
  let y := M.2.1
  let h := M.2.2
  x.length==a && y.length==b && x.all (· < 5) && y.all (· < 5) &&
    x.eraseDups.length==a && y.eraseDups.length==b &&
    h.all (fun p => p.1 < 5 && p.2 < 5 && !x.contains p.1 && !y.contains p.2) &&
    h.length ≤ h.eraseDups.length+1 &&
    Graphs.indices.all (fun j => (h.map Prod.fst).count j ≤ 2 && (h.map Prod.snd).count j ≤ 2) &&
    16 ≤ weight M + 2*(a+b)

def code (p : List ℕ) (M : Mask) (swap : Bool) : ℕ :=
  let r := rename p
  let left := if swap then M.2.1 else M.1
  let right := if swap then M.1 else M.2.1
  let bit := fun i j => 2^(10+2*(5*r i+r j))
  (left.map (fun i => 2^(r i))).sum + (right.map (fun j => 2^(5+r j))).sum +
    (M.2.2.map fun h => if swap then bit h.2 h.1 else bit h.1 h.2).sum

def images (M : Mask) := perms.flatMap fun p => [code p M false,code p M true]

def check (a b : ℕ) (L : Batch) (n : ℕ) : Bool :=
  let checked := L.map fun w =>
    let u := images w.1
    (valid a b w.1 && u.eraseDups.length==w.2,u.foldl Nat.min (2^61))
  checked.all Prod.fst && (checked.map Prod.snd).eraseDups.length==L.length &&
    (L.map Prod.snd).sum==n

theorem restrict {a b H D : ℤ} (left : 0≤a ∧ a≤2) (right : 0≤b ∧ b≤2)
    (rows : H≤2*(5-a)) (cols : H≤2*(5-b)) (d₁ : D≤6-a) (d₂ : D≤6-b)
    (bound : 2*(10-a-b)-H-D≤4) :
    (a=0 ∧ b=0) ∨ (a=1 ∧ b=1) ∨ (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) ∨ (a=2 ∧ b=2) := by
  omega

theorem smooth_impossible {a H D : ℤ} (ram : a≤4)
    (paired : H=2*(5-a)) (allFixed : D=H) (injective : D≤5-a) : False := by omega

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

theorem covers00 : check 0 0 masks00 45 = true := by decide +kernel
theorem covers11 : check 1 1 masks11 505 = true := by decide +kernel
theorem covers12 : check 1 2 masks12 480 = true := by decide +kernel
theorem covers22 : check 2 2 masks22 1070 = true := by decide +kernel

end D19.Biquadratic
