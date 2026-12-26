import D19.JetSlice

/-! One reduction for each finite collection, then the projection
forgetting all but four distances. The total degree is controlled before
inferring finiteness. -/

namespace D19.Jet
open Finset

structure Grid (C : Type*) where
  genus : C → ℕ
  H : C → ℕ
  nodes : {c | H c = 0}.Finite

variable {C D : Type*}

def exceptional (X : Grid C) := {c | violates (X.genus c) (X.H c)}

def SumBound (X : Grid C) (n : ℕ) :=
  ∀ s : Finset C, (s : Set C) ⊆ exceptional X → ∑ c ∈ s, X.H c ≤ n

/-- A common good reduction with the images still distinct and integral.
A symbol is the only obstruction to lying in the derivative loci. After
excluding this obstruction, intersections with two generic fibres are
counted by the selected components, with at most ten marked rulings. -/
structure Reduction (X : Grid C) (s : Finset C) where
  p : ℕ
  hp : 0 < p
  h0 : ℕ
  lines : Filtration p h0
  count : 0 < h0 → (∀ c ∈ s, Symbol p (X.genus c) (X.H c) → False) →
    ∃ U V : Slice (budget p), ∃ a b m : C → ℕ,
      (∀ c ∈ s, X.H c=a c+b c+m c) ∧
      (∑ c ∈ s, a c) ≤ U.size ∧ (∑ c ∈ s, b c) ≤ V.size ∧ (∑ c ∈ s, m c) ≤ 10*8

theorem common_cut {X : Grid C} {s : Finset C} (R : Reduction X s)
    (sub : (s : Set C) ⊆ exceptional X) : ∑ c ∈ s, X.H c ≤ 32*cutDegree := by
  have pos : 0 < budget R.p := by
    have := R.hp
    unfold budget twist
    positivity
  obtain ⟨U,V,a,b,m,h,hu,hv,hm⟩ := R.count (section_pos R.hp R.lines)
    (fun _ hc Z => slope R.hp Z (sub hc))
  rw [sum_congr (rfl : s=s) h,sum_add_distrib,sum_add_distrib]
  apply le_trans _ two_slices
  have x := hu.trans (slice_bound pos U)
  have y := hv.trans (slice_bound pos V)
  omega

def Simultaneous (X : Grid C) :=
  ∀ s : Finset C, (s : Set C) ⊆ exceptional X → Nonempty (Reduction X s)

theorem four {X : Grid C} (R : Simultaneous X) : SumBound X (32*cutDegree) := by
  intro s hs
  obtain ⟨Z⟩ := R s hs
  exact common_cut Z hs

theorem finite {X : Grid C} {n : ℕ} (h : SumBound X n) :
    (exceptional X).Finite ∧ {c | X.genus c ≤ 1}.Finite := by
  have e : (exceptional X).Finite := by
    by_contra hi
    obtain ⟨s,hs,card⟩ := Set.Infinite.exists_subset_card_eq hi (n+1)
    have z := h s hs
    have k : s.card ≤ ∑ c ∈ s, X.H c := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun _ h => (hs h).1
    omega
  refine ⟨e, (X.nodes.union e).subset ?_⟩
  intro c hc
  change X.genus c ≤ 1 at hc
  change X.H c = 0 ∨ violates (X.genus c) (X.H c)
  unfold violates
  omega

/-- A curve on a normal cover is indexed by its strict transform. The
map on components is only constrained in positive grid degree. -/
structure Forget (X : Grid C) (Y : Grid D) (r : ℕ) where
  down : C → D
  b : C → ℕ
  cases : ∀ c, 0 < X.H c →
    0 < b c ∧ X.H c=b c*Y.H (down c) ∧
    (b c:ℤ)*(2*Y.genus (down c)-2:ℤ) ≤ (2*X.genus c-2:ℤ)
  residue : ∀ [DecidableEq D] (d : D) (s : Finset C), (∀ c ∈ s, 0<X.H c) →
    ∑ c ∈ s with down c = d, b c ≤ 2^(r-4)

theorem pass {X : Grid C} {Y : Grid D} {r : ℕ} (F : Forget X Y r)
    {c : C} (e : c ∈ exceptional X) : F.down c ∈ exceptional Y := by
  obtain ⟨pos,bd⟩ := e
  obtain ⟨hb,hc,rh⟩ := F.cases c pos
  rw [hc] at pos bd
  rw [Nat.cast_mul] at bd
  refine ⟨Nat.pos_of_mul_pos_left pos,?_⟩
  apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg (F.b c))
  linarith only [rh,bd]

theorem forget {X : Grid C} {Y : Grid D} {r : ℕ} (hr : 4 ≤ r)
    (F : Forget X Y r) (R : Simultaneous Y) : SumBound X (2^(r+1)*cutDegree) := by
  classical
  intro s hs
  let t := s.image F.down
  have maps : ∀ c ∈ s, F.down c ∈ t := fun _ hc => mem_image_of_mem _ hc
  have h : (t : Set D) ⊆ exceptional Y := by
    intro d hd
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
    exact pass F (hs hc)
  have pos : ∀ c ∈ s, 0 < X.H c := fun _ hc => (hs hc).1
  rw [← sum_fiberwise_of_maps_to maps X.H]
  calc
    _ ≤ ∑ d ∈ t, 2^(r-4)*Y.H d := by
      apply sum_le_sum
      intro d _
      apply le_trans _ (Nat.mul_le_mul_right _ (F.residue d s pos))
      rw [sum_mul]
      apply sum_le_sum
      intro c hc
      obtain ⟨hc,hd⟩ := mem_filter.mp hc
      rw [(F.cases c (pos c hc)).2.1,hd]
    _ ≤ 2^(r-4)*(32*cutDegree) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (four R t h)
    _ = _ := by
      rw [← mul_assoc, show (32:ℕ)=2^5 from rfl,← pow_add,show r-4+5=r+1 by omega]

theorem total_degree {X : Grid C} {r : ℕ} (hr : 4≤r)
    {Y : Grid D} (F : Forget X Y r) (R : Simultaneous Y) :
    SumBound X (2^(r+1)*cutDegree) ∧
    (exceptional X).Finite ∧ {c | X.genus c ≤ 1}.Finite :=
  ⟨forget hr F R,finite (forget hr F R)⟩

/-- Away from at most ten marked rulings the full inverse degree is
sixteen. Each ruling contributes eight instead. -/
theorem base_images {a b d : ℕ} (sum : 16*a+8*b ≤ 32*d) (marks : b≤10) :
    a+b ≤ 2*d+5 := by omega

theorem individual {a b d h : ℕ} (sum : 16*a+8*b ≤ 32*d) (marks : b≤10)
    (cover : h ≤ 8*(a+b)) : h ≤ 8*(2*d+5) := by omega

theorem canonical_bound {r n d : ℕ} (s : 2*n ≤ (r-3)*(2^(r+1)*d)) :
    n ≤ (r-3)*2^r*d := by
  rw [pow_succ] at s
  linarith


theorem low_canonical {X : Grid C} {r : ℕ}
    (sums : SumBound X (2^(r+1)*cutDegree)) (k : C → ℕ)
    (formula : ∀ c, 2*k c=(r-3)*X.H c) (s : Finset C) (low : ∀ c ∈ s, X.genus c ≤ 1) :
    ∑ c ∈ s, k c ≤ (r-3)*2^r*cutDegree := by
  have sub : (↑(s.filter (fun c => 0 < X.H c)) : Set C) ⊆ exceptional X := by
    intro c hc
    obtain ⟨hc,hp⟩ := mem_filter.mp hc
    have g := low c hc
    exact ⟨hp,by omega⟩
  have same : ∑ c ∈ s, X.H c = ∑ c ∈ s with 0 < X.H c, X.H c := by
    rw [sum_filter]
    apply sum_congr rfl
    intro c _
    split <;> omega
  apply canonical_bound
  rw [mul_sum]
  simp only [formula,← mul_sum]
  rw [same]
  exact Nat.mul_le_mul_left _ (sums _ sub)

end D19.Jet
