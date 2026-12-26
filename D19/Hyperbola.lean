import D19.Cross

/-! Sharpness of the seven-centre threshold, over the rationals. -/
namespace D19.Hyperbola

def rd (x y a b : ℚ) : Prop := ∃ d : ℚ, d^2=(x-a)^2+(y-b)^2

def points : Set ℚ :=
  {x | ∃ y : ℚ, x*y=1/8 ∧ rd x y (1/2) (1/2) ∧ rd x y (-1/2) (-1/2) ∧
    rd x y (1/40) 5 ∧ rd x y (-1/40) (-5) ∧ rd x y (1/72) 9 ∧ rd x y (-1/72) (-9)}

theorem focus (x y s : ℚ) (h : x*y=1/8) (sign : s^2=1) : rd x y (s/2) (s/2) := by
  refine ⟨x+y-s/2,?_⟩
  linear_combination 2*h-sign/4

theorem pair {x y a b u : ℚ} (nx : x≠0) (h : x*y=1/8) (k : a*b=1/8)
    (r : u^2=x^2+b^2) : rd x y a b := by
  have eq : x*(y-b)= -b*(x-a) := by linear_combination h-k
  refine ⟨(x-a)*u/x,?_⟩
  field_simp
  linear_combination (x-a)^2*r-(x*(y-b)-b*(x-a))*eq

theorem six {x : ℚ} (nz : x≠0) (p : x∈Cross.solutions) : x∈points := by
  obtain ⟨u,v,r,s⟩ := p
  let y := 1/(8*x)
  have h : x*y=1/8 := by unfold y; field_simp
  refine ⟨y,h,focus x y 1 h (by norm_num),focus x y (-1) h (by norm_num),
    pair (u:=u) nz h (by norm_num) ?_,pair (u:=u) nz h (by norm_num) ?_,
    pair (u:=v) nz h (by norm_num) ?_,pair (u:=v) nz h (by norm_num) ?_⟩ <;>
    norm_num <;> assumption

theorem infinite : points.Infinite := by
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective Cross.injective)
  rintro _ ⟨n,rfl⟩
  have nz : (Cross.orbit n).p ≠ 0 := by
    obtain ⟨_,h⟩ := (Cross.orbit n).hp
    omega
  exact six (div_ne_zero (by exact_mod_cast nz) (Cross.den_ne _)) (Cross.on_axes _)

end D19.Hyperbola
