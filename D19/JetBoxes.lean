import D19.Simplex

/-! A packing of the exponent vectors by complete integer boxes. The
slack variable is determined uniquely and carries no jet coordinate. -/
noncomputable section
namespace D19.Boxes
open Finset Simplex

variable {I : Type} [Fintype I] [DecidableEq I]

def energy (w e : I → ℕ) := ∑ i, w i * e i

def indices (w : I → ℕ) (t : ℕ) :=
  (Fintype.piFinset fun _ : I => range (t+1)).filter (fun e => energy w e ≤ t)

def cube (w : I → ℕ) := Fintype.piFinset (fun i => range (w i))

def slack (w : I → ℕ) := ∑ i, w i

def code (w : I → ℕ) (a : Option I → ℕ) (i : I) := a (some i) / w i

def rems (w : I → ℕ) (a : Option I → ℕ) (i : I) := a (some i) % w i

def kept (w : I → ℕ) (t : ℕ) (a : Option I → ℕ) := energy w (code w a) ≤ t

instance (w : I → ℕ) (t : ℕ) (a : Option I → ℕ) : Decidable (kept w t a) :=
  inferInstanceAs (Decidable (energy w (code w a) ≤ t))

def pack (w : I → ℕ) (T : ℕ) (z : (I → ℕ) × (I → ℕ)) : Option I → ℕ
  | none => T - (energy w z.1 + ∑ i, z.2 i)
  | some i => w i * z.1 i + z.2 i

theorem cube_mem {w b : I → ℕ} : b ∈ cube w ↔ ∀ i, b i < w i := by
  simp [cube, Fintype.mem_piFinset]

variable {w : I → ℕ}

theorem mem_indices (pos : ∀ i, 0 < w i) {t : ℕ} {e : I → ℕ} :
    e ∈ indices w t ↔ energy w e ≤ t := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  have l : 1 * e i ≤ w i * e i := Nat.mul_le_mul_right (e i) (pos i)
  have u : w i * e i ≤ energy w e :=
    single_le_sum (f:=fun j => w j * e j) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact mem_range.mpr (by omega)

theorem unpack (pos : ∀ i, 0 < w i) (T : ℕ) (z : (I → ℕ) × (I → ℕ))
    (hz : z.2 ∈ cube w) :
    code w (pack w T z)=z.1 ∧ rems w (pack w T z)=z.2 := by
  have l := cube_mem.mp hz
  constructor
  · funext i
    dsimp only [code,pack]
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (pos i), Nat.div_eq_of_lt (l i), Nat.zero_add]
  · funext i
    dsimp only [rems,pack]
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (l i)]

theorem pack_mem (pos : ∀ i, 0 < w i) {t : ℕ} {z : (I → ℕ) × (I → ℕ)}
    (hz : z ∈ indices w t ×ˢ cube w) :
    pack w (t+slack w) z ∈ (points (Option I) (t+slack w)).filter (kept w t) := by
  obtain ⟨he,hb⟩ := mem_product.mp hz
  rw [mem_indices pos] at he
  have h : ∑ i, z.2 i ≤ slack w := sum_le_sum fun i _ => (cube_mem.mp hb i).le
  rw [mem_filter,mem,Fintype.sum_option]
  refine ⟨?_,?_⟩
  · dsimp only [pack]
    rw [sum_add_distrib]
    exact Nat.sub_add_cancel (Nat.add_le_add he h)
  · unfold kept
    rw [(unpack pos _ z hb).1]
    exact he

theorem code_total (w : I → ℕ) (T : ℕ) {a : Option I → ℕ}
    (ha : a ∈ points (Option I) T) :
    a none + (energy w (code w a) + ∑ i, rems w a i) = T := by
  rw [mem,Fintype.sum_option] at ha
  unfold energy code rems
  rw [← sum_add_distrib]
  simpa only [Nat.div_add_mod] using ha

theorem repack (w : I → ℕ) {T : ℕ} {a : Option I → ℕ} (ha : a ∈ points (Option I) T) :
    pack w T (code w a,rems w a) = a := by
  funext x
  cases x with
  | none =>
    dsimp only [pack]
    have := code_total w T ha
    omega
  | some i => exact Nat.div_add_mod _ _

theorem lost (w : I → ℕ) (t : ℕ) {a : Option I → ℕ}
    (ha : a ∈ points (Option I) (t+slack w)) (h : ¬ kept w t a) : a none < slack w := by
  have := code_total w _ ha
  unfold kept at h
  omega

theorem box_sum (pos : ∀ i, 0 < w i) (t : ℕ) (f : (I → ℕ) → ℝ) :
    ∑ a ∈ points (Option I) (t+slack w), (if kept w t a then f (code w a) else 0) =
    (cube w).card * ∑ e ∈ indices w t, f e := by
  classical
  rw [← sum_filter]
  symm
  calc
    _ = ∑ z ∈ indices w t ×ˢ cube w, f z.1 := by
      rw [sum_product]
      simp [mul_sum]
    _ = _ := by
      refine sum_bij (fun z _ => pack w (t+slack w) z)
        (fun _ hz => pack_mem pos hz) ?_ ?_ ?_
      · intro z hz b hb h
        obtain ⟨p,q⟩ := unpack pos (t+slack w) z (mem_product.mp hz).2
        obtain ⟨r,s⟩ := unpack pos (t+slack w) b (mem_product.mp hb).2
        dsimp only at h
        rw [h] at p q
        exact Prod.ext (p.symm.trans r) (q.symm.trans s)
      · intro a ha
        obtain ⟨ha,hk⟩ := mem_filter.mp ha
        refine ⟨(code w a,rems w a),mem_product.mpr ⟨(mem_indices pos).mpr hk,
          cube_mem.mpr fun i => Nat.mod_lt _ (pos i)⟩,repack w ha⟩
      · intro z hz
        rw [(unpack pos _ z (mem_product.mp hz).2).1]

end D19.Boxes
