import D19.Complement

/-! Exactness of binary elimination. A row is a natural number with finite
binary support. We work directly with the cardinality of the set of all
subset sums. Nothing about the correctness of an external solver is needed. -/

namespace D19.Complement

def sums : List ℕ → List ℕ
  | [] => [0]
  | a::l => sums l ++ (sums l).map (a ^^^ ·)

def Closed (H : ℕ → Prop) : Prop :=
  H 0 ∧ ∀ {x y}, H x → H y → H (x ^^^ y)

def holds (H : ℕ → Prop) (l : List ℕ) := ∀ x ∈ l, H x

theorem holds_cons {H : ℕ → Prop} {l : List ℕ} {a : ℕ} :
    holds H (a::l) ↔ H a ∧ holds H l := by
  simp [holds]

theorem mem_sums_cons {a y : ℕ} {l : List ℕ} :
    y ∈ sums (a::l) ↔ y ∈ sums l ∨ ∃ z ∈ sums l, a ^^^ z = y := by
  simp only [sums,List.mem_append,List.mem_map]

theorem closed_sums (l : List ℕ) : Closed (· ∈ sums l) := by
  induction l with
  | nil =>
    simp [sums, Closed]
  | cons a l ih =>
    refine ⟨mem_sums_cons.mpr (.inl ih.1),?_⟩
    intro x y hx hy
    apply mem_sums_cons.mpr
    rcases mem_sums_cons.mp hx with hx | ⟨u,hu,rfl⟩ <;>
      rcases mem_sums_cons.mp hy with hy | ⟨v,hv,rfl⟩
    · exact .inl (ih.2 hx hy)
    · exact .inr ⟨x ^^^ v,ih.2 hx hv,by rw [← Nat.xor_assoc,Nat.xor_comm a,Nat.xor_assoc]⟩
    · exact .inr ⟨u ^^^ y,ih.2 hu hy,(Nat.xor_assoc _ _ _).symm⟩
    · left
      rw [Nat.xor_assoc,Nat.xor_comm u,Nat.xor_assoc a v u,← Nat.xor_assoc a a,Nat.xor_self,Nat.zero_xor,
        Nat.xor_comm v]
      exact ih.2 hu hv

theorem contains (l : List ℕ) : holds (· ∈ sums l) l := by
  induction l with
  | nil => simp [holds]
  | cons a l ih =>
    rw [holds_cons]
    refine ⟨mem_sums_cons.mpr (.inr ⟨0,(closed_sums l).1,Nat.xor_zero a⟩),?_⟩
    exact fun x hx => mem_sums_cons.mpr (.inl (ih x hx))

theorem span_le {H : ℕ → Prop} {l : List ℕ} (c : Closed H) (h : holds H l) :
    holds H (sums l) := by
  induction l with
  | nil => simpa [holds,sums] using c.1
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := holds_cons.mp h
    intro x hx
    rcases mem_sums_cons.mp hx with hx | ⟨y,hy,rfl⟩
    · exact ih ht _ hx
    · exact c.2 ha (ih ht _ hy)

def step (z x : ℕ) := min z (z ^^^ x)

theorem step_cases (z x : ℕ) : step z x=z ∨ step z x=z ^^^ x := by
  unfold step
  rw [min_def]
  split <;> simp

theorem reduce_iff {H : ℕ → Prop} {p : List ℕ} (c : Closed H)
    (hp : holds H p) (z : ℕ) : H (p.foldl step z) ↔ H z := by
  induction p generalizing z with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := holds_cons.mp hp
    rw [List.foldl_cons,ih hl]
    rcases step_cases z x with h|h
    · rw [h]
    · rw [h]
      exact ⟨fun t => by simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using c.2 t hx,
        fun t => c.2 t hx⟩

theorem insert_iff (H : ℕ → Prop) (p : List ℕ) (z : ℕ) :
    holds H (insertPivot z p) ↔ H z ∧ holds H p := by
  induction p with
  | nil => exact holds_cons
  | cons x l ih =>
    rw [insertPivot]
    split
    · exact holds_cons
    · rw [holds_cons,ih,holds_cons,and_left_comm]

theorem update_iff {H : ℕ → Prop} (c : Closed H) (p : List ℕ) (z : ℕ) :
    holds H (update p z) ↔ H z ∧ holds H p := by
  change holds H (if p.foldl step z == 0 then p else insertPivot (p.foldl step z) p) ↔ _
  split
  · rename_i e
    have hz : H (p.foldl step z) := (beq_iff_eq.mp e).symm ▸ c.1
    exact ⟨fun h => ⟨(reduce_iff c h z).mp hz,h⟩,And.right⟩
  · rw [insert_iff]
    exact ⟨fun h => ⟨(reduce_iff c h.2 z).mp h.1,h.2⟩,
      fun h => ⟨(reduce_iff c h.2 z).mpr h.1,h.2⟩⟩

theorem fold_iff {H : ℕ → Prop} (c : Closed H) (l p : List ℕ) :
    holds H (l.foldl update p) ↔ holds H l ∧ holds H p := by
  induction l generalizing p with
  | nil => simp [holds]
  | cons x l ih =>
    rw [List.foldl_cons,ih,update_iff c,holds_cons,and_left_comm,and_assoc]

theorem same_sums (l : List ℕ) :
    (sums l).toFinset = (sums (l.foldl update [])).toFinset := by
  ext x
  simp only [List.mem_toFinset]
  constructor
  · apply span_le (closed_sums _)
    exact ((fold_iff (closed_sums _) l []).mp (contains _)).1
  · apply span_le (closed_sums _)
    exact (fold_iff (closed_sums _) l []).mpr ⟨contains _,by simp [holds]⟩

theorem leading {x : ℕ} (hx : x ≠ 0) : x / 2^x.log2 = 1 := by
  apply Nat.div_eq_of_lt_le
  · rw [one_mul]
    exact (Nat.le_log2 hx).mp le_rfl
  · have h : x < 2^(x.log2+1) := Nat.lt_log2_self
    rwa [pow_succ,mul_comm] at h

theorem lower {x y : ℕ} : x < 2^y.log2 ↔ x=0 ∨ x.log2 < y.log2 := by
  by_cases h : x=0
  · simp [h]
  · rw [or_iff_right h,← not_le,← not_le,Nat.le_log2 h]

def triangular : List ℕ → Prop
  | [] => True
  | x::l => x≠0 ∧ (∀ y∈l, y<2^x.log2) ∧ triangular l

theorem quotient_stable {p : List ℕ} {k : ℕ}
    (small : ∀ x∈p, x<2^k) (z : ℕ) : p.foldl step z / 2^k = z / 2^k := by
  induction p generalizing z with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons,ih (fun y hy => small y (by simp [hy]))]
    rcases step_cases z x with h|h
    · rw [h]
    · rw [h,Nat.xor_div_two_pow,Nat.div_eq_of_lt (small x (by simp)),Nat.xor_zero]

theorem avoids (z x : ℕ) (hx : x≠0) : step z x / 2^x.log2 ≠ 1 := by
  intro hz
  have h : step z x ≤ step z x ^^^ x := by
    rcases step_cases z x with h|h
    · rw [h]
      exact (show step z x ≤ z ^^^ x from min_le_right _ _).trans'
        (le_of_eq h.symm)
    · rw [h,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
      exact (le_of_eq h.symm).trans (min_le_left _ _)
  have u : (step z x ^^^ x)/2^x.log2=0 := by
    rw [Nat.xor_div_two_pow,hz,leading hx,Nat.xor_self]
  have v := Nat.div_le_div_right (c:=2^x.log2) h
  omega

theorem avoids_all {p : List ℕ} (t : triangular p) (z : ℕ) :
    ∀ x ∈ p, p.foldl step z / 2^x.log2 ≠ 1 := by
  induction p generalizing z with
  | nil => simp
  | cons x l ih =>
    rw [triangular] at t
    intro y hy
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl|hy
    · rw [quotient_stable t.2.1]
      exact avoids _ _ t.1
    · exact ih t.2.2 _ y hy

theorem insert_tri {p : List ℕ} {z : ℕ} (t : triangular p) (nz : z≠0)
    (dis : ∀ x∈p, z/2^x.log2≠1) : triangular (insertPivot z p) := by
  induction p with
  | nil => simp [insertPivot,triangular,nz]
  | cons x l ih =>
    rw [triangular] at t
    have ne : z.log2 ≠ x.log2 := fun eq => dis x (by simp) (eq ▸ leading nz)
    rw [insertPivot]
    split
    · rename_i h
      have le : x.log2 ≤ z.log2 :=
        (Nat.le_log2 nz).mpr (((Nat.le_log2 t.1).mp le_rfl).trans h.le)
      have lt : x<2^z.log2 := lower.mpr (.inr (by omega))
      rw [triangular]
      refine ⟨nz,?_,by rw [triangular]; exact t⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact lt
      · exact (t.2.1 _ hy).trans (((Nat.le_log2 t.1).mp le_rfl).trans_lt lt)
    · rename_i h
      have le : z.log2 ≤ x.log2 :=
        (Nat.le_log2 t.1).mpr (((Nat.le_log2 nz).mp le_rfl).trans (by omega))
      rw [triangular]
      refine ⟨t.1,(insert_iff (· < 2^x.log2) l z).mpr ⟨lower.mpr (.inr (by omega)),
        t.2.1⟩,ih t.2.2 (fun y hy => dis y (by simp [hy]))⟩

theorem echelon (l : List ℕ) : triangular (l.foldl update []) := by
  suffices ∀ p, triangular p → triangular (l.foldl update p) from this [] trivial
  induction l with
  | nil => exact fun _ h => h
  | cons x l ih =>
    intro p hp
    rw [List.foldl_cons]
    apply ih
    change triangular (if p.foldl step x == 0 then p else insertPivot (p.foldl step x) p)
    split
    · exact hp
    · rename_i h
      exact insert_tri hp (by simpa using h) (avoids_all hp x)

theorem unique_sums {p : List ℕ} (t : triangular p) : (sums p).Nodup := by
  induction p with
  | nil => simp [sums]
  | cons x l ih =>
    rw [triangular] at t
    have hn := ih t.2.2
    have small : holds (· < 2^x.log2) (sums l) :=
      span_le ⟨by positivity,fun a b => Nat.xor_lt_two_pow a b⟩ t.2.1
    have inj : Function.Injective (x ^^^ ·) := by
      intro a b e
      simpa only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] using
        congrArg (fun y => x ^^^ y) e
    rw [sums,List.nodup_append]
    refine ⟨hn,hn.map inj,?_⟩
    intro a ha b hb
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    intro eq
    have e := congrArg (· / 2^x.log2) eq
    simp only [Nat.xor_div_two_pow,leading t.1,Nat.div_eq_of_lt (small _ ha),
      Nat.div_eq_of_lt (small _ hv),Nat.xor_zero] at e
    omega

theorem number_sums (l : List ℕ) : (sums l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sums,List.length_append,List.length_map,ih,List.length_cons,pow_succ]
    omega

theorem rank_correct (rows : List ℕ) : (sums rows).toFinset.card = 2^rank rows := by
  rw [same_sums,List.toFinset_card_of_nodup (unique_sums (echelon rows)),number_sums]
  rfl

end D19.Complement
