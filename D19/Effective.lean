import D19.Heights

/-! A second input, effective truncated Vojta on incidence varieties.
The recursion only manipulates natural-number bounds. Its geometric certificates
are furnished by generic-fibre arguments, outside this arithmetic kernel. -/
namespace D19.Effective

/-- Projection leaf, positive-dimensional generic fibre with exceptional child,
or finite union. A leaf with e=c=0 handles an empty set. -/
inductive Plan
  | leaf (e c : ℕ)
  | step (m b c : ℕ) (exceptional : Plan)
  | union (left right : Plan)

def Plan.bound : Plan → ℕ
  | .leaf e c => e+c
  | .step m b c q => max (2*(m+b+c)+1) q.bound
  | .union q r => max q.bound r.bound

/-- Each point is represented by its image height, parameter height, and
normalized log discriminant bound. -/
structure Datum where
  h : ℝ
  t : ℝ
  delta : ℝ
  ht : 0 ≤ t
  hd : 0 ≤ delta

def Datum.cost (p : Datum) := 1+p.t+p.delta

/-- Outside the exceptional set, k is a presented canonical height.
The first inequality is obtained from a section. The second uses Theorem A
with tolerance 1/(2m), and constant one on a positive-dimensional variety. -/
def Outside (m b c : ℕ) (p : Datum) : Prop :=
  0<m ∧ ∃ k : ℝ, p.h ≤ m*k+b*p.t+c ∧
    k ≤ p.delta+(p.h+p.t)/(2*m)+1

def Valid : Plan → Set Datum → Prop
  | .leaf e c, S => ∀ p ∈ S, p.h ≤ e*p.t+c
  | .step m b c q, S => ∃ E : Set Datum, Valid q E ∧
      ∀ p ∈ S, p ∈ E ∨ Outside m b c p
  | .union q r, S => ∃ S₁ S₂, Valid q S₁ ∧ Valid r S₂ ∧ S ⊆ S₁ ∪ S₂

theorem outside_estimate {m b c : ℕ} {p : Datum} (x : Outside m b c p) :
    p.h ≤ 2*(m:ℝ)*p.delta + (2*(b:ℝ)+1)*p.t + 2*c + 2*m := by
  obtain ⟨hm,k,hs,hv⟩ := x
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have h' : k-p.delta-1 ≤ (p.h+p.t)/(2*m) := by linarith
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)*m)] at h'
  linarith

theorem linear_cost {p : Datum} {a b c M : ℝ}
    (h : p.h ≤ a*p.delta+b*p.t+c) (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) :
    p.h ≤ M*p.cost := by
  unfold Datum.cost
  linarith [mul_le_mul_of_nonneg_right ha p.hd, mul_le_mul_of_nonneg_right hb p.ht]

theorem enlarge {p : Datum} {A B : ℕ} (h : p.h ≤ A*p.cost) (ab : A≤B) :
    p.h ≤ B*p.cost := by
  have h0 : 0 ≤ p.cost := by unfold Datum.cost; linarith [p.ht,p.hd]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ab) h0)

theorem compile (q : Plan) {S : Set Datum} (valid : Valid q S) :
    ∀ p ∈ S, p.h ≤ q.bound*p.cost := by
  induction q generalizing S with
  | leaf e c =>
    intro p hp
    rw [Valid] at valid
    rw [Plan.bound]
    apply linear_cost (a:=0) (b:=e) (c:=c)
    · simpa using valid p hp
    all_goals push_cast; linarith [Nat.cast_nonneg (α:=ℝ) e,Nat.cast_nonneg (α:=ℝ) c]
  | step m b c q ih =>
    intro p hp
    rw [Valid] at valid
    obtain ⟨E,hE,sub⟩ := valid
    rw [Plan.bound]
    rcases sub p hp with h | h
    · exact enlarge (ih hE p h) (le_max_right _ _)
    · apply enlarge (A:=2*(m+b+c)+1) _ (le_max_left _ _)
      apply linear_cost (a:=2*m) (b:=2*b+1) (c:=2*c+2*m)
      · linarith [outside_estimate h]
      all_goals push_cast; linarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) b,
        Nat.cast_nonneg (α:=ℝ) c]
  | union q r ihq ihr =>
    intro p hp
    rw [Valid] at valid
    obtain ⟨S₁,S₂,h₁,h₂,sub⟩ := valid
    rw [Plan.bound]
    rcases sub hp with l|r
    · exact enlarge (ihq h₁ p l) (le_max_left _ _)
    · exact enlarge (ihr h₂ p r) (le_max_right _ _)

/-- A dimension-decreasing construction of valid certificates.
One recursion on the whole exceptional set includes all its components. -/
def Reducible (stage : ℕ → Set Datum → Prop) : Prop :=
  ∀ d S, stage d S →
    (∃ e c, Valid (.leaf e c) S) ∨
    (∃ m b c E d', d'<d ∧ stage d' E ∧ (∀ p ∈ S, p ∈ E ∨ Outside m b c p)) ∨
    (∃ A B d', d'<d ∧ stage d' A ∧ stage d' B ∧ S ⊆ A ∪ B)

theorem descend {stage : ℕ → Set Datum → Prop} (reduce : Reducible stage)
    (d : ℕ) (S : Set Datum) (hs : stage d S) : ∃ q, Valid q S := by
  induction d using Nat.strong_induction_on generalizing S with
  | h d ih =>
    rcases reduce d S hs with ⟨e,c,h⟩|⟨m,b,c,E,t,lt,hE,h⟩|⟨A,B,t,lt,hA,hB,h⟩
    · exact ⟨.leaf e c,h⟩
    · obtain ⟨q,hq⟩ := ih t lt E hE
      exact ⟨.step m b c q,by rw [Valid]; exact ⟨E,hq,h⟩⟩
    · obtain ⟨q,hq⟩ := ih t lt A hA
      obtain ⟨r,hr⟩ := ih t lt B hB
      exact ⟨.union q r,by rw [Valid]; exact ⟨A,B,hq,hr,h⟩⟩

theorem uniform_effective {stage : ℕ → Set Datum → Prop} (reduce : Reducible stage)
    {d : ℕ} {S : Set Datum} (hs : stage d S) :
    ∃ L : ℕ, ∀ p ∈ S, p.h ≤ L*p.cost := by
  obtain ⟨q,hq⟩ := descend reduce d S hs
  exact ⟨q.bound,compile q hq⟩

end D19.Effective
