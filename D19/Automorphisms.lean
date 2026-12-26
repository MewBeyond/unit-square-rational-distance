import D19.Cube

/-! The full group on the canonical coordinates. The first bit
chooses an opposite pair, the second a coordinate in the pair. -/
namespace D19.Aut
open Finset Cube
abbrev Corner := Bool × Bool
abbrev Code := Bool × (Bool → Bool) × (Corner → Bool)
abbrev Space (K : Type*) := Corner → K

def perm (c : Code) (i : Corner) : Corner :=
  (c.1 ^^ i.1, c.2.1 i.1 ^^ i.2)

theorem count : Fintype.card Code=128 := by
  simp [Code,Corner]

variable {K : Type*} [Field K]

def action (c : Code) (x : Space K) (i : Corner) := eps (c.2.2 i)*x (perm c i)
def form (x : Space K) := ∑ i, eps i.1 * x i^2

/-- The data remaining after comparison on the quadric and on the
eight nodes in its distinguished section at infinity. -/
structure Normal (A : Space K → Space K) where
  rows : Corner → Space K
  linear : ∀ x i, A x i=dot (rows i) x
  onto : Function.Surjective A
  cube : ∀ x, Cube.unit x → Cube.unit (A x)
  scale : K
  quadric : ∀ x, form (A x)=scale*form x

theorem permutation {f : Corner → Corner} (inj : Function.Injective f)
    {r : K} [CharZero K] (h : ∀ i, (eps i.1:K)=r*eps (f i).1) :
    ∃ (b : Bool) (g : Bool → Bool), ∀ i, f i=(b ^^ i.1, g i.1 ^^ i.2) := by
  let b := (f (false,false)).1
  let g := fun i => (f (i,false)).2
  have hr : r=eps b := by
    have e : 1=r*eps b := h (false,false)
    calc
      r = r*(eps b:K)^2 := by rw [eps_sq,mul_one]
      _ = eps b := by rw [pow_two,← mul_assoc,← e,one_mul]
  have first (i : Corner) : (f i).1=(b ^^ i.1) := by
    have u := h i
    rw [hr] at u
    revert u
    generalize (f i).1=m
    cases b <;> cases i.1 <;> cases m <;> norm_num [eps]
  refine ⟨b,g,?_⟩
  rintro ⟨u,v⟩
  apply Prod.ext (first (u,v))
  change (f (u,v)).2=(g u ^^ v)
  cases v
  · simp [g]
  · have d : (f (u,true)).2 ≠ g u := by
      intro e
      have q : f (u,true)=f (u,false) := Prod.ext (by rw [first,first]) e
      have := inj q
      simp at this
    revert d
    generalize (f (u,true)).2=m
    cases g u <;> cases m <;> decide

variable [CharZero K]

theorem classify {A : Space K → Space K} (M : Normal A) : ∃ c : Code, A=action c := by
  have row (i : Corner) : ∃ (j : Corner) (s : Bool), ∀ x, A x i=eps s * x j := by
    have h (x) (u : Cube.unit x) : dot (M.rows i) x ^2=1 := by
      rw [← M.linear]
      exact M.cube x u i
    obtain ⟨j,s,h⟩ := monomial h
    exact ⟨j,s,fun x => (M.linear x i).trans (h x)⟩
  choose f s h using row
  have inj : Function.Injective f := by
    intro i j e
    by_contra d
    obtain ⟨x,xh⟩ := M.onto (fun k => if k=i then 1 else 0)
    have eq : (A x i)^2=(A x j)^2 := by
      rw [h,h,mul_pow,mul_pow,eps_sq,eps_sq,e]
    simp [xh,Ne.symm d] at eq
  have q (i : Corner) : (eps i.1:K)=M.scale*eps (f i).1 := by
    let x : Space K := fun j => if j=f i then 1 else 0
    have e : form x=(eps (f i).1:K) := by
      unfold form
      rw [sum_eq_single_of_mem (f i) (mem_univ _)]
      · simp [x]
      · intro j _ d; simp [x,d]
    have a : form (A x)=(eps i.1:K) := by
      unfold form
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · rw [h,mul_pow,eps_sq]; simp [x]
      · intro j _ d
        have d' : f j≠f i := fun e => d (inj e)
        rw [h]; simp [x,d']
    exact a.symm.trans ((M.quadric x).trans (by rw [e]))
  obtain ⟨b,g,e⟩ := permutation inj q
  exact ⟨(b,g,s),funext fun x => funext fun i => by rw [h,e]; rfl⟩

theorem faithful : Function.Injective (action (K:=K)) := by
  intro u v e
  have signs : u.2.2=v.2.2 := by
    funext i
    have h := congrFun (congrFun e (fun _ => 1)) i
    exact eps_inj (by simpa [action] using h : (eps (u.2.2 i):K)=eps (v.2.2 i))
  have q (i) : perm u i=perm v i := by
    by_contra d
    have h := congrFun (congrFun e (fun j => if j=perm u i then 1 else 0)) i
    have ne := eps_ne_zero (K:=K) (u.2.2 i)
    simp [action,Ne.symm d,ne] at h
  have b : u.1=v.1 := by simpa [perm] using congrArg Prod.fst (q (false,false))
  have g : u.2.1=v.2.1 := by
    funext i
    simpa [perm] using congrArg Prod.snd (q (i,false))
  exact Prod.ext b (Prod.ext g signs)

theorem complete {A : Space K → Space K} (M : Normal A) : ∃! c : Code, A=action c := by
  obtain ⟨c,h⟩ := classify M
  exact ⟨c,h,fun _ hc => faithful (hc.symm.trans h)⟩

omit [CharZero K] in
theorem preserves (c : Code) (x : Space K) (t : K) :
    form (action c x) = eps c.1 * form x ∧
    balanced (action c x (false,false)) (action c x (false,true))
      (action c x (true,false)) (action c x (true,true)) t =
    balanced (x (false,false)) (x (false,true)) (x (true,false)) (x (true,true)) t := by
  rcases c with ⟨b,f,s⟩
  simp only [form,Fintype.sum_prod_type,Fintype.sum_bool,balanced,action,perm,mul_pow,eps_sq,one_mul]
  cases b <;> cases f false <;> cases f true <;>
    constructor <;> simp [eps] <;> ring

omit [CharZero K] in
theorem normal (c : Code) : Nonempty (Normal (action (K:=K) c)) := by
  let rows : Corner → Space K := fun i j => if j=perm c i then eps (c.2.2 i) else 0
  refine ⟨⟨rows,?_,?_,?_,eps c.1,fun x => (preserves c x 0).1⟩⟩
  · intro x i
    simp [action,dot,rows]
  · intro y
    let back : Corner → Corner := fun p =>
      (c.1 ^^ p.1,c.2.1 (c.1 ^^ p.1) ^^ p.2)
    have inv (i) : back (perm c i)=i := by simp [back,perm]
    refine ⟨fun j => eps (c.2.2 (back j))*y (back j),?_⟩
    funext i
    dsimp only [action]
    rw [inv,← mul_assoc,← pow_two,eps_sq,one_mul]
  · intro x h i
    simp only [action,mul_pow,eps_sq,one_mul]
    exact h _

end D19.Aut
