import D19.Conics

/-! Dual conic pencil, T=2 times its off-diagonal entry. -/
namespace D19.Conics
open Graphs (G sub mul conjG xy)

def dualQuad (a b c d u v : G) : Vec :=
  let mid := sub (add (mul u (add c d)) (mul v (add a b))) (mul (2,0) (mul u v))
  let norm := mul (mul (sub u a) (sub u b)) (mul (sub v c) (sub v d))
  [o,neg (mul (2,0) mid),sub (sq mid) (four norm)]

def dualConstraints : Mask → List Vec
  | ([a,b],[c,d],h) => h.map fun p =>
      dualQuad (xy a) (xy b) (conjG (xy c)) (conjG (xy d)) (xy p.1) (conjG (xy p.2))
  | _ => []

def dualExcluded (M : Mask) : Bool :=
  (kernel 4 ((dualConstraints M).flatMap fun q => [z::q,q++[z]])).isEmpty

def survivors := dualReps.filter fun u => !(dualExcluded u.1)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem dual_survivors : survivors = [
    (([0,1],[0,1],[(2,2),(3,3)]),4),
    (([0,3],[0,3],[(1,1),(2,2)]),2)] := by decide

theorem parameters :
    dualConstraints ([0,1],[0,1],[(2,2),(3,3)]) = [[o,(4,0),(-4,0)],[o,(4,0),(-4,0)]] ∧
    dualConstraints ([0,3],[0,3],[(1,1),(2,2)]) = [[o,z,(-4,0)],[o,z,(-4,0)]] := by
  decide

theorem dual_diagonal {k : Type*} [Field k] {t : k} (p : t^2-4=0)
    (nonsing : t*(2-t) ≠ 0) : t= -2 := by
  have h : (2-t)*(t+2)=0 := by linear_combination -p
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left (right_ne_zero_of_mul nonsing))

theorem dual_edge {k : Type*} [Field k] [CharZero k] {t : k}
    (p : t^2+4*t-4=0) : (t+2)^2=8 ∧ t*(1-t) ≠ 0 := by
  constructor
  · linear_combination p
  · intro he
    rcases mul_eq_zero.mp he with e|e
    · rw [e] at p; norm_num at p
    · rw [(sub_eq_zero.mp e).symm] at p; norm_num at p

theorem conic_totals :
    4*2+2*1=10 ∧ 10*4=40 ∧ 56+40=96 ∧ 96+8+2=106 := by decide

end D19.Conics
