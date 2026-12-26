import D19.Dual

/-! Orbit counting and the branch budget for ordinary conics. -/
namespace D19.Conics

def labels := [0,1,2,3]
def perms := labels.flatMap fun i =>
  (labels.filter fun j => j != i && j != 3-i).map fun j => [i,j,3-j,3-i,4]
def rename (p : List ℕ) (i : ℕ) := p[i]?.getD 5

/-- Encode tangent sets and hits in disjoint bit intervals. -/
def code (p : List ℕ) (M : Mask) (swap : Bool) : ℕ :=
  let r := rename p
  let left := if swap then M.2.1 else M.1
  let right := if swap then M.1 else M.2.1
  let bit := fun i j => 2^(10+5*r i+r j)
  (left.map (fun i => 2^(r i))).sum + (right.map (fun j => 2^(5+r j))).sum +
    (M.2.2.map fun h => if swap then bit h.2 h.1 else bit h.1 h.2).sum

def images (graph : Bool) (M : Mask) :=
  perms.flatMap (fun p => if graph then [code p M false] else [code p M false,code p M true])

def uniqueCount (graph : Bool) (L : List (Mask × ℕ)) :=
  ((L.flatMap fun w => images graph w.1).eraseDups).length

def generalValid (M : Mask) (n : ℕ) : Bool :=
  M.1.all (· < n) && M.2.1.all (· < n) &&
  M.1.eraseDups.length==M.1.length && M.2.1.eraseDups.length==M.2.1.length &&
  M.2.2.eraseDups.length==M.2.2.length &&
  M.2.2.all (fun p => p.1<n && p.2<n && !M.1.contains p.1 && !M.2.1.contains p.2)

def weight (M : Mask) := M.2.2.length+(M.2.2.filter (fun p => p.1==p.2)).length

def graphValid (M : Mask) : Bool :=
  generalValid M 5 && M.1.isEmpty && M.2.1.length ≤ 2 &&
  (M.2.2.map Prod.fst).eraseDups.length == M.2.2.length &&
  Graphs.indices.all (fun j => (M.2.2.map Prod.snd).count j ≤ 2) &&
  11 ≤ weight M + 2*M.2.1.length

def otherValid (dual : Bool) (M : Mask) : Bool :=
  generalValid M 4 && M.1.length ≤ 2 && M.2.1.length ≤ 2 &&
  ((M.1.length+M.2.1.length == 4) == dual) &&
  labels.all (fun j => (M.2.2.map Prod.fst).count j ≤ 2 &&
                       (M.2.2.map Prod.snd).count j ≤ 2) &&
  12 ≤ weight M + 2*(M.1.length+M.2.1.length)

def cert (graph : Bool) (valid : Mask → Bool) (u : Mask × ℕ) :=
  valid u.1 && (images graph u.1).eraseDups.length == u.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem mask_inputs :
    graphReps.all (cert true graphValid) = true ∧
    ordinaryReps.all (cert false (otherValid false)) = true ∧
    dualReps.all (cert false (otherValid true)) = true := by decide

set_option maxRecDepth 9000 in
set_option maxHeartbeats 7000000 in
theorem orbit_sizes :
    uniqueCount true graphReps = 320 ∧ uniqueCount false ordinaryReps = 197 ∧
    uniqueCount false dualReps = 138 := by decide

/-- D is the number of matched diagonal points and O the off-diagonal hits.
With no marked tangent, all four vertices and a disjoint permutation
of four off-diagonal pairs are forced. -/
theorem ordinary_restriction {a b D O : ℤ}
    (ha : 0≤a ∧ a≤2) (hb : 0≤b ∧ b≤2) (hd : D≤4)
    (h₁ : D+O≤2*(4-a)) (h₂ : D+O≤2*(4-b)) (d₁ : D≤4-a) (d₂ : D≤4-b)
    (low : 2*(8-a-b)-2*D-O≤4) : (1≤a ∧ 1≤b) ∨
      (a=0 ∧ b=0 ∧ D=4 ∧ O=4) := by omega

theorem quadratic_graph_restriction {a m f : ℤ} (ha : 0≤a ∧ a≤2) (hm : m≤5)
    (hf : f≤m ∧ f≤5-a) (low : 15-2*a-m-f≤4) :
    (a=1 ∧ m=5 ∧ f=4) ∨ (a=2 ∧ 4≤m ∧ 7≤m+f) := by omega

end D19.Conics
