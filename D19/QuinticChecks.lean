import D19.Quintic

/-! Each block fixes two of the five free signs. The kernel checks the
other three, including both projective roots of the consistency quadratic. -/
namespace D19.Higher.Quintic
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option Elab.async false

def octet (a b c u v : ℕ) (i j : Bool) : List ℕ :=
  ([false,true].flatMap fun k => [false,true].flatMap fun m => [false,true].map fun n =>
    (i,j,k,m,n)).map (trial a b c u v)

def octets (a b c u v : ℕ) :=
  [octet a b c u v false false, octet a b c u v false true,
   octet a b c u v true false, octet a b c u v true true].flatten

theorem finite_0 : octet 0 1 2 3 4 false false = [2,2,2,2,3,3,1,1] := by
  decide +kernel

theorem finite_1 : octet 0 1 2 3 4 false true = [2,2,2,2,3,3,1,1] := by
  decide +kernel

theorem finite_2 : octet 0 1 2 3 4 true false = [2,2,2,2,3,3,3,3] := by
  decide +kernel

theorem finite_3 : octet 0 1 2 3 4 true true = [2,2,2,2,3,3,3,3] := by
  decide +kernel

theorem edge_0 : octet 0 1 4 2 3 false false = [2,2,2,2,3,3,3,3] := by
  decide +kernel

theorem edge_1 : octet 0 1 4 2 3 false true = [2,2,2,2,3,3,3,3] := by
  decide +kernel

theorem edge_2 : octet 0 1 4 2 3 true false = [2,2,2,2,3,3,3,3] := by
  decide +kernel

theorem edge_3 : octet 0 1 4 2 3 true true = [2,2,2,2,3,3,3,3] := by
  decide +kernel

theorem diagonal_0 : octet 0 3 4 1 2 false false = [2,2,2,2,3,3,3,3] := by
  decide +kernel

theorem diagonal_1 : octet 0 3 4 1 2 false true = [2,2,2,2,3,3,3,3] := by
  decide +kernel

theorem diagonal_2 : octet 0 3 4 1 2 true false = [2,2,2,2,3,3,3,3] := by
  decide +kernel

theorem diagonal_3 : octet 0 3 4 1 2 true true = [2,2,2,2,3,3,3,3] := by
  decide +kernel

def table := octets 0 1 2 3 4 ++ octets 0 1 4 2 3 ++ octets 0 3 4 1 2

theorem sign_coverage : cases.length=32 ∧ cases.eraseDups.length=32 ∧
    Fintype.card Signs5=32 := by decide

theorem summary : table.length=96 ∧ table.count 1=4 ∧ table.count 2=48 ∧
    table.count 3=44 ∧ table.count 0=0 := by
  unfold table octets
  rw [finite_0,finite_1,finite_2,finite_3,edge_0,edge_1,edge_2,edge_3,
      diagonal_0,diagonal_1,diagonal_2,diagonal_3]
  decide

end D19.Higher.Quintic
