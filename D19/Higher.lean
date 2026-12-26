import D19.QuinticChecks

/-! Higher graphs. Geometric translation of the odd-fibre tests is in the paper. -/
namespace D19.Higher
open Conics (Mask uniqueCount cert weight)
def valid (n : ℕ) (g : Mask) : Bool :=
  let active := g.2.1
  let rows := g.2.2.map Prod.fst
  let cols := g.2.2.map Prod.snd
  let cap := fun j => if active.contains j then n%2 else n%2+2
  g.1.isEmpty && (active.all (· < 5)) && active.eraseDups.length==active.length &&
    rows.all (· < 5) && cols.all (· < 5) && rows.eraseDups.length==rows.length &&
    Graphs.indices.all (fun j => cols.count j ≤ cap j) &&
    (if n==3 then active.length==3 || active.length==4 else active.length==1) &&
    1 + (Graphs.indices.map cap).sum ≤ weight g

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem configurations :
    cubicReps.all (cert true (valid 3)) = true ∧
    quarticReps.all (cert true (valid 4)) = true ∧
    uniqueCount true cubicReps=200 ∧ uniqueCount true quarticReps=20 ∧
    five.length+four.length=cubicReps.length := by decide +kernel

theorem graph_budget {n odd m f b : ℤ} (hn : 3≤n) (lo : n+4≤odd)
    (hm : m≤5) (hf : f≤m) (red : b=5+odd-m-f) (low : b≤4)
    (parity : (odd-n)%2=0) :
    (n=3 ∧ ((odd=7 ∧ ((m=4 ∧ f=4) ∨ (m=5 ∧ 3≤f))) ∨
      (odd=9 ∧ m=5 ∧ f=5))) ∨
    (n=4 ∧ odd=8 ∧ m=5 ∧ 4≤f) ∨ (n=5 ∧ odd=9 ∧ m=5 ∧ f=5) := by omega

theorem quintic_types {a b c : ℤ}
    (h : a+b+c=5) (o : a+3*b+5*c=9) (p : 0≤b ∧ 0≤c) :
    (a=3 ∧ b=2 ∧ c=0) ∨ (a=4 ∧ b=0 ∧ c=1) := by omega

theorem rows_total :
    5*(5+28+4+1)+10=200 ∧ 5*4=20 ∧ 5+10=15 ∧
    3*2^5=96 := by decide

/-- The numerical and incidence conclusions are independent of curve height inputs. -/
def Certified : Prop :=
  uniqueCount true cubicReps=200 ∧ uniqueCount true quarticReps=20 ∧
  five.all (fun e => cubicCheck e.1) = true ∧ four.all (fun e => fourCheck e.1) = true ∧
  quarticReps.all (fun e => quarticCheck e.1) = true ∧
  Quintic.table.length=96 ∧ Quintic.table.count 0=0

theorem certified : Certified :=
  ⟨configurations.2.2.1,configurations.2.2.2.1,five_checks.2,cubic_four.2,quartic_checks.2,
   Quintic.summary.1,Quintic.summary.2.2.2.2⟩

end D19.Higher
