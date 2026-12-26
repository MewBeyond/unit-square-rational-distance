import D19.Covers

/-! Exact finite calculation with Gaussian integers. Labels 0,1,2,3,4 are
the ordered vertices and infinity. A missing match is coded by 5. -/
namespace D19.Graphs
abbrev G := ℤ × ℤ
def mul (z w : G) : G := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def sub (z w : G) : G := (z.1-w.1,z.2-w.2)
def conjG (z : G) : G := (z.1,-z.2)
def xy : ℕ → G
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (0,1)
  | _ => (1,1)
def bracket (i j : ℕ) : G :=
  if i == 4 then (1,0) else if j == 4 then (-1,0) else sub (xy i) (xy j)

structure Frame where
  i : ℕ
  j : ℕ
  k : ℕ
  u : ℕ
  v : ℕ

/-- Cross-ratio coordinates sending the ordered triple to 0,1,infinity. -/
def value (s : Frame) (x : ℕ) : G × G :=
  (mul (bracket x s.i) (bracket s.j s.k),mul (bracket x s.k) (bracket s.j s.i))
def hits (s t : Frame) (x y : ℕ) : Bool :=
  let a := value s x
  let b := value t y
  mul a.1 (conjG b.2) == mul a.2 (conjG b.1)

def triples : List Frame := [
  ⟨0,1,2,3,4⟩,⟨0,1,3,2,4⟩,⟨0,1,4,2,3⟩,⟨0,2,3,1,4⟩,⟨0,2,4,1,3⟩,
  ⟨0,3,4,1,2⟩,⟨1,2,3,0,4⟩,⟨1,2,4,0,3⟩,⟨1,3,4,0,2⟩,⟨2,3,4,0,1⟩]
def orderings (t : Frame) : List Frame :=
  let ⟨a,b,c,u,v⟩ := t
  [⟨a,b,c,u,v⟩,⟨a,c,b,u,v⟩,⟨b,a,c,u,v⟩,⟨b,c,a,u,v⟩,⟨c,a,b,u,v⟩,⟨c,b,a,u,v⟩]
def indices := [0,1,2,3,4]

def imageOf (s t : Frame) (x : ℕ) : ℕ :=
  if x==s.i then t.i else if x==s.j then t.j else if x==s.k then t.k
  else if hits s t x t.u then t.u else if hits s t x t.v then t.v else 5

def vec : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 15
  | _ => 0

def branch (p : List ℕ) : List ℕ :=
  (((indices.zipWith (fun i j => vec i ^^^ vec j) p) ++
    ((indices.filter (fun i => !(p.contains i))).map vec)).filter (· != 0))

def subgroup (b : List ℕ) : List ℕ :=
  b.foldl (fun a v => if a.contains v then a else a ++ a.map (· ^^^ v)) [0]

def lowPatterns (s : Frame) : List (List ℕ) :=
  (((triples.flatMap orderings).map (fun t => indices.map (imageOf s t))).filter
    fun p => (branch p).length ≤ 4)

def expected : List (List ℕ) := [
 [5,5,2,3,4],[5,1,5,3,4],[5,1,2,4,3],[5,1,4,3,0],[5,4,2,3,0],[0,5,2,5,4],
 [0,5,2,4,1],[0,5,4,3,2],[0,1,5,5,4],[0,1,5,4,2],[0,1,2,3,5],[0,1,4,5,3],
 [0,2,1,3,4],[0,4,5,3,1],[0,4,2,5,3],[1,0,3,2,4],[2,3,0,1,4],[3,1,2,0,4],
 [4,5,2,3,1],[4,1,5,3,2],[4,1,2,5,0]]

def valid (t : Frame) : Bool :=
  let xs := [t.i,t.j,t.k,t.u,t.v]
  xs.all (fun i => i < 5) && xs.eraseDups.length == 5 && t.u < t.v

theorem frame_count :
    triples.length = 10 ∧
    triples.all (fun s => valid s && s.i < s.j && s.j < s.k) = true ∧
    (triples.flatMap orderings).all valid = true ∧
    ((triples.flatMap orderings).map (fun s => (s.i,s.j,s.k))).eraseDups.length = 60 := by
  decide

def found := (triples.flatMap lowPatterns).eraseDups

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem classification : found.length = 21 ∧ found.all (expected.contains ·) = true ∧
    expected.all (found.contains ·) = true := by decide

def number (b n : ℕ) :=
  (expected.filter (fun p => (branch p).length == b && (subgroup (branch p)).length == n)).length

set_option maxRecDepth 4096 in
theorem profile_count : number 2 2 = 3 ∧ number 4 4 = 10 ∧ number 4 8 = 8 := by decide

theorem totals :
    number 2 2 * (16/2) = 24 ∧ number 4 4 * (16/4) + number 4 8 * (16/8) = 56 := by
  rw [profile_count.1,profile_count.2.1,profile_count.2.2]
  decide

end D19.Graphs
