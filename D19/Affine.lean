import D19.Equations

/-! Rank and multiplicity calculations in isotropic coordinates.
The parameter set can include the infinity label on a translated chart. -/
namespace D19
variable {k ι : Type*} [Field k] [Fintype ι]

def sheet (A B : ι → k) (u v : k) (d : ι → k) : Prop :=
  ∀ i, d i ^ 2 = (u-A i)*(v-B i)

/-- A nonzero relation among the rows of the full affine Jacobian. -/
def rankDrop (A B : ι → k) (u v : k) (d : ι → k) : Prop :=
  ∃ l : ι → k, (∃ i, l i ≠ 0) ∧ (∀ j, 2*l j*d j=0) ∧
    (∑ j, l j*(v-B j))=0 ∧ (∑ j, l j*(u-A j))=0

theorem affine_criterion [CharZero k] {A B : ι → k} {u v : k} {d : ι → k}
    (ia : Function.Injective A) (ib : Function.Injective B) (p : sheet A B u v d) :
    rankDrop A B u v d ↔ ∃ i, u = A i ∧ v = B i := by
  classical
  constructor
  · rintro ⟨l,⟨i,hi⟩,hd,ha,hb⟩
    have zero (j : ι) (hj : l j ≠ 0) : u = A j ∨ v = B j := by
      have hz := (mul_eq_zero.mp (hd j)).resolve_left (mul_ne_zero twice_ne_zero hj)
      have he := p j
      rw [hz,zero_pow (by decide : 2 ≠ 0)] at he
      exact (mul_eq_zero.mp he.symm).imp sub_eq_zero.mp sub_eq_zero.mp
    refine ⟨i,?_⟩
    rcases zero i hi with hu | hv
    · refine ⟨hu,?_⟩
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at ha
      · exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hi)
      · intro j _ hji
        by_cases hj : l j = 0
        · rw [hj,zero_mul]
        have hbj := (zero j hj).resolve_left fun hj' => hji (ia (hj'.symm.trans hu))
        rw [hbj,sub_self,mul_zero]
    · refine ⟨?_,hv⟩
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hb
      · exact sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hi)
      · intro j _ hji
        by_cases hj : l j = 0
        · rw [hj,zero_mul]
        have haj := (zero j hj).resolve_right fun hj' => hji (ib (hj'.symm.trans hv))
        rw [haj,sub_self,mul_zero]
  · rintro ⟨i,rfl,rfl⟩
    have dz : d i = 0 := by
      have he := p i
      simp at he
      exact he
    refine ⟨fun j => if i=j then 1 else 0, ⟨i,by simp⟩,?_,?_,?_⟩
    · intro j
      by_cases h : i=j
      · subst j; simp [dz]
      · simp [h]
    · simp
    · simp

def signed (z : k) : Bool → k
  | false => z
  | true => -z

theorem signed_sq (z : k) (b : Bool) : signed z b ^ 2 = z^2 := by
  cases b <;> simp [signed]

theorem signed_inj [CharZero k] {z : k} (hz : z ≠ 0) : Function.Injective (signed z) := by
  have hn : z ≠ -z := by
    intro e
    apply mul_ne_zero twice_ne_zero hz
    linear_combination e
  rintro (_|_) (_|_) <;> simp [signed,hn,Ne.symm hn]

theorem signed_surj {z w : k} (hw : w^2=z^2) : ∃ b, signed z b = w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with h|h
  · exact ⟨false,h.symm⟩
  · exact ⟨true,h.symm⟩

abbrev Signs (ι : Type*) := Σ i : ι, ({j : ι // j ≠ i} → Bool)
abbrev Node (A B : ι → k) :=
  {p : k × k × (ι → k) // sheet A B p.1 p.2.1 p.2.2 ∧ rankDrop A B p.1 p.2.1 p.2.2}

variable [DecidableEq ι]

theorem sign_count :
    Fintype.card (Signs ι) = Fintype.card ι * 2 ^ (Fintype.card ι - 1) := by
  have hc (i : ι) : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
    simp
  unfold Signs
  rw [Fintype.card_sigma]
  simp [hc]

/-- One choice of square root for each ordered pair of distinct labels suffices. -/
noncomputable def nodeEquiv [CharZero k] (A B : ι → k)
    (ia : Function.Injective A) (ib : Function.Injective B)
    (s : ι → ι → k) (hs : ∀ i j, s i j ^ 2 = (A i-A j)*(B i-B j)) :
    Signs ι ≃ Node A B := by
  let vals (i : ι) (p : {j // j ≠ i} → Bool) (j : ι) :=
    if h : j=i then 0 else signed (s i j) (p ⟨j,h⟩)
  have ok (i : ι) (p : {j // j ≠ i} → Bool) : sheet A B (A i) (B i) (vals i p) := by
    intro j
    by_cases h : j=i
    · subst j; simp [vals]
    · simp [vals,h,signed_sq,hs]
  let f : Signs ι → Node A B := fun ⟨i,p⟩ =>
    ⟨(A i,B i,vals i p),ok i p,(affine_criterion ia ib (ok i p)).mpr ⟨i,rfl,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨i,p⟩ ⟨j,q⟩ e
    have hij : i=j := ia (congrArg (fun z : Node A B => z.val.1) e)
    subst j
    have pq : p=q := by
      funext z
      have hn : s i z.val ≠ 0 := by
        intro ze
        have he := hs i z.val
        rw [ze,zero_pow (by decide : 2 ≠ 0)] at he
        rcases mul_eq_zero.mp he.symm with h₁|h₂
        · exact z.property (ia (sub_eq_zero.mp h₁).symm)
        · exact z.property (ib (sub_eq_zero.mp h₂).symm)
      apply signed_inj hn
      have ev := congrArg (fun w : Node A B => w.val.2.2 z.val) e
      simpa [f,vals,z.property] using ev
    rw [pq]
  · rintro ⟨⟨u,v,d⟩,hd,hr⟩
    change sheet A B u v d at hd
    obtain ⟨i,hu,hv⟩ := (affine_criterion ia ib hd).mp hr
    subst u v
    have sel (z : {j : ι // j ≠ i}) : ∃ b, signed (s i z.val) b = d z.val :=
      signed_surj ((hd z.val).trans (hs i z.val).symm)
    let p := fun z => Classical.choose (sel z)
    refine ⟨⟨i,p⟩,Subtype.ext ?_⟩
    change (A i,B i,vals i p) = (A i,B i,d)
    suffices vals i p=d by rw [this]
    funext j
    by_cases h : j=i
    · subst j
      have h0 := hd i
      simp at h0
      simp [vals,h0]
    · simpa [p,vals,h] using Classical.choose_spec (sel ⟨j,h⟩)

theorem square_affine_count : Fintype.card (Signs (Fin 4)) = 32 := by
  rw [sign_count]; decide

end D19
