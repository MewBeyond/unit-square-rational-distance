import D19.SurfaceCount

/-! The two affine Jacobians for the concrete square and their relation
to the split cover. All chart counts are cardinalities of actual loci. -/
namespace D19.Square
variable {k : Type*} [Field k]
abbrev V := Bool × Bool
abbrev Roots (k : Type*) := V → k

def alpha (i : k) : V → k
  | (false,false) => 0
  | (true,false) => 1
  | (false,true) => i
  | (true,true) => 1+i

def dist (h : k) (p q : V) : k :=
  if p=q then 0 else if p.1=q.1 || p.2=q.2 then 1 else h

theorem injective [CharZero k] {i : k} (hi : i^2= -1) :
    Function.Injective (alpha i) := by
  have h₀ : i ≠ 0 := by intro e; rw [e] at hi; norm_num at hi
  have h₁ : i ≠ 1 := by intro e; rw [e] at hi; norm_num at hi
  have h₂ : 1+i ≠ 0 := by
    intro e
    have h : i= -1 := by linear_combination e
    rw [h] at hi; norm_num at hi
  rintro ⟨(_|_),(_|_)⟩ ⟨(_|_),(_|_)⟩ <;>
    simp [alpha,h₀,h₁,h₂,Ne.symm h₀,Ne.symm h₁,Ne.symm h₂]

theorem distances {i h : k} (hi : i^2= -1) (hh : h^2=2) (p q : V) :
    dist h p q ^ 2 = (alpha i p-alpha i q)*(alpha (-i) p-alpha (-i) q) := by
  rcases p with ⟨(_|_),(_|_)⟩ <;> rcases q with ⟨(_|_),(_|_)⟩ <;>
    simp [alpha,dist,hh] <;> first | ring1 | linear_combination hi

def rowX (x : k) (j : V) : k := if j.1 then x-1 else x
def rowY (y : k) (j : V) : k := if j.2 then y-1 else y

def affine (x y : k) (z : Roots k) :=
  raw x y (z (false,false)) (z (true,false)) (z (false,true)) (z (true,true)) 1

def jacobian (x y : k) (z : Roots k) : Prop :=
  ∃ l : Roots k, (∃ j, l j≠0) ∧ (∀ j, 2*l j*z j=0) ∧
    (∑ j, l j*rowX x j)=0 ∧ (∑ j, l j*rowY y j)=0

def model (z : Roots k) :=
  eliminated (z (false,false)) (z (true,false)) (z (false,true)) (z (true,true)) 1

def reducedJac (z : Roots k) : Prop :=
  let A := normCoord (z (false,false)) (z (true,false)) 1
  let B := normCoord (z (false,false)) (z (false,true)) 1
  ∃ p q : k, (p≠0 ∨ q≠0) ∧
    (p+q*(A+B-2))*z (false,false)=0 ∧ (p+q*A)*z (true,false)=0 ∧
    (p+q*B)*z (false,true)=0 ∧ p*z (true,true)=0

theorem equations {i : k} (hi : i^2= -1) (x y : k) (z : Roots k) :
    affine x y z ↔ sheet (alpha i) (alpha (-i)) (x+i*y) (x-i*y) z := by
  have eq (j : V) : (x+i*y-alpha i j)*(x-i*y-alpha (-i) j) =
      (rowX x j)^2+(rowY y j)^2 := by
    rcases j with ⟨(_|_),(_|_)⟩ <;> simp [alpha,rowX,rowY] <;>
      first | linear_combination -(y-1)^2*hi | linear_combination -y^2*hi
  unfold sheet
  simp_rw [eq]
  constructor
  · rintro ⟨a,b,c,d⟩ ⟨(_|_),(_|_)⟩ <;> first | exact a | exact b | exact c | exact d
  · exact fun h => ⟨h (false,false),h (true,false),h (false,true),h (true,true)⟩

theorem ranks [CharZero k] {i : k} (hi : i^2= -1) (x y : k) (z : Roots k) :
    jacobian x y z ↔ rankDrop (alpha i) (alpha (-i)) (x+i*y) (x-i*y) z := by
  have h (j : V) : x-i*y-alpha (-i) j=rowX x j-i*rowY y j ∧
      x+i*y-alpha i j=rowX x j+i*rowY y j := by
    rcases j with ⟨(_|_),(_|_)⟩ <;> simp [alpha,rowX,rowY] <;> constructor <;> ring
  unfold jacobian rankDrop
  have sum (l : Roots k) (i : k) :
      (∑ j, l j*(rowX x j+i*rowY y j))=
      (∑ j, l j*rowX x j)+i*(∑ j, l j*rowY y j) := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]; ring
  simp_rw [fun j => (h j).1,fun j => (h j).2,sub_eq_add_neg,← neg_mul,sum]
  constructor
  · rintro ⟨l,n,hz,hx,hy⟩
    exact ⟨l,n,hz,by rw [hx,hy]; ring,by rw [hx,hy]; ring⟩
  · rintro ⟨l,n,hz,hm,hp⟩
    refine ⟨l,n,hz,?_,?_⟩
    · linear_combination hm/2+hp/2
    · apply mul_left_cancel₀ (show i≠0 by intro e; rw [e] at hi; norm_num at hi)
      linear_combination hp/2-hm/2


def vec (l m n p : k) : Roots k
  | (false,false) => l
  | (true,false) => m
  | (false,true) => n
  | (true,true) => p

theorem rows [CharZero k] (x y : k) (z : Roots k) :
    jacobian x y z ↔
    ∃ l m n p : k, (l≠0 ∨ m≠0 ∨ n≠0 ∨ p≠0) ∧
      l*z (false,false)=0 ∧ m*z (true,false)=0 ∧ n*z (false,true)=0 ∧
      p*z (true,true)=0 ∧ (l+m+n+p)*x=m+p ∧ (l+m+n+p)*y=n+p := by
  have sums (L : Roots k) :
      ((∑ j, L j*rowX x j)=0 ∧ (∑ j, L j*rowY y j)=0) ↔
      (L (false,false)+L (true,false)+L (false,true)+L (true,true))*x =
        L (true,false)+L (true,true) ∧
      (L (false,false)+L (true,false)+L (false,true)+L (true,true))*y =
        L (false,true)+L (true,true) := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,rowX,rowY,if_true,Bool.false_eq_true,if_false]
    constructor
    · rintro ⟨a,b⟩; exact ⟨by linear_combination a,by linear_combination b⟩
    · rintro ⟨a,b⟩; exact ⟨by linear_combination a,by linear_combination b⟩
  constructor
  · rintro ⟨L,hn,hz,hs⟩
    simp only [mul_assoc] at hz
    have zero (j : V) := (mul_eq_zero.mp (hz j)).resolve_left twice_ne_zero
    refine ⟨L (false,false),L (true,false),L (false,true),L (true,true),?_,
      zero _,zero _,zero _,zero _,(sums L).mp hs⟩
    rcases hn with ⟨⟨(_|_),(_|_)⟩,hj⟩ <;> tauto
  · rintro ⟨l,m,n,p,hn,ha,hb,hc,hd,hx,hy⟩
    refine ⟨vec l m n p,?_,?_,(sums _).mpr ⟨hx,hy⟩⟩
    · rcases hn with h|h|h|h
      · exact ⟨(false,false),h⟩
      · exact ⟨(true,false),h⟩
      · exact ⟨(false,true),h⟩
      · exact ⟨(true,true),h⟩
    · rintro ⟨(_|_),(_|_)⟩ <;> simp only [vec,mul_assoc,ha,hb,hc,hd,mul_zero]

theorem eliminate_rank [CharZero k] {x y : k} {z : Roots k} (pt : affine x y z) :
    jacobian x y z ↔ reducedJac z := by
  obtain ⟨e,f,_⟩ := distance_differences pt
  unfold reducedJac
  dsimp only
  rw [rows,← e,← f]
  constructor
  · rintro ⟨l,m,n,p,h,ha,hb,hc,hd,hx,hy⟩
    let q := -(l+m+n+p)/2
    have hx' : p+q*(2*1*x)= -m := by unfold q; linear_combination -hx
    have hy' : p+q*(2*1*y)= -n := by unfold q; linear_combination -hy
    have ha' : p+q*(2*1*x+2*1*y-2)=l := by
      unfold q; linear_combination -hx-hy
    refine ⟨p,q,?_,?_,?_,?_,hd⟩
    · by_contra! hz
      rw [hz.1,hz.2] at hx' hy' ha'
      rcases h with h|h|h|h
      · apply h; linear_combination -ha'
      · apply h; linear_combination hx'
      · apply h; linear_combination hy'
      · exact h hz.1
    · rwa [ha']
    · rw [hx',neg_mul,hb,neg_zero]
    · rw [hy',neg_mul,hc,neg_zero]
  · rintro ⟨p,q,h,ha,hb,hc,hd⟩
    refine ⟨p+q*(2*1*x+2*1*y-2),-(p+q*(2*1*x)),-(p+q*(2*1*y)),p,?_,ha,
      by rw [neg_mul,hb,neg_zero],by rw [neg_mul,hc,neg_zero],hd,by ring,by ring⟩
    by_contra! hn
    rcases h with h|h
    · exact h hn.2.2.2
    · apply h
      linear_combination -hn.1/2-hn.2.1/2-hn.2.2.1/2-hn.2.2.2/2

abbrev RawAffine (k : Type*) [Field k] :=
  {p : k × k × Roots k // affine p.1 p.2.1 p.2.2 ∧ jacobian p.1 p.2.1 p.2.2}
abbrev CanonAffine (k : Type*) [Field k] :=
  {z : Roots k // model z ∧ reducedJac z}

def fromRoots (z : Roots k) : k × k × Roots k :=
  (normCoord (z (false,false)) (z (true,false)) 1/(2*1),
   normCoord (z (false,false)) (z (false,true)) 1/(2*1),z)

noncomputable def dropXY [CharZero k] : RawAffine k ≃ CanonAffine k where
  toFun p := ⟨p.val.2.2,raw_to_eliminated p.property.1,
    (eliminate_rank p.property.1).mp p.property.2⟩
  invFun p := by
    have h : affine (fromRoots p.val).1 (fromRoots p.val).2.1 p.val :=
      inverse_map one_ne_zero p.property.1
    exact ⟨fromRoots p.val,h,(eliminate_rank h).mpr p.property.2⟩
  left_inv p := by
    obtain ⟨x,y,_⟩ := distance_differences p.property.1
    apply Subtype.ext
    change fromRoots p.val.2.2 = p.val
    unfold fromRoots
    rw [← x,← y,mul_div_cancel_left₀ _ (by norm_num),mul_div_cancel_left₀ _ (by norm_num)]
  right_inv _ := rfl

end D19.Square
