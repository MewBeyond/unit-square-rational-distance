import D19.ChowFamily

/-! Genus of each connected geometric component of the five moving pencils.
The coordinate height inequality retains both genus and parameter height. -/

namespace D19.Fibres

inductive Family
  | ruling | line | slope | circle | centred

open Family

def degree (r : ℕ) : Family → ℤ
  | slope | centred => 2^(r-1)
  | _ => 2^r

def branch (r : ℕ) : Family → ℤ
  | ruling => r+1
  | slope => 2*(r:ℤ)-2
  | circle => 2*r+2
  | _ => 2*r

def genus (r : ℕ) : Family → ℤ
  | ruling | slope => 1+scale r*(r-3 : ℤ)
  | line => 1+2*scale r*(r-2 : ℤ)
  | circle => 1+2*scale r*(r-1 : ℤ)
  | centred => 1+scale r*(r-2 : ℤ)

def pieces : Family → ℤ
  | slope | centred => 2
  | _ => 1

theorem table {r : ℕ} (hr : 4≤r) (F : Family) :
    pieces F*degree r F=2^r ∧ 2≤genus r F ∧
    ∀ g, RH g 0 (degree r F) (branch r F) ↔ g=genus r F := by
  have u : (2:ℤ)*2^(r-1)=2^r := by
    conv_rhs => rw [show r=r-1+1 by omega,pow_succ]
    ring
  have s := scale_pos r
  have p : 1≤scale r := by omega
  have a : (1:ℤ) ≤ (r:ℤ)-3 := by omega
  have b := mul_le_mul_of_nonneg_left a s.le
  have q : RH (genus r F) 0 (degree r F) (branch r F) := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := fibre_formula hr
    cases F
    · exact h₅
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  refine ⟨?_,?_,fun g => ⟨fun h => genus_unique h q,fun e => e.symm ▸ q⟩⟩
  · cases F <;> simp [pieces,degree,u]
  · cases F <;> simp only [genus] <;> linarith

theorem five :
    genus 4 ruling=5 ∧ genus 4 line=17 ∧ genus 4 slope=5 ∧
    genus 4 circle=25 ∧ genus 4 centred=9 := by decide

end D19.Fibres

namespace D19.Heights
variable {P : Type*} {point : Presentation → P → Prop} {h : P → ℝ}

/-- Keep the actual degree in the estimate, even though the choice
of eta precedes the presentation. -/
theorem weighted (tc : TheoremC point h) (hn : ∀ p, 0≤h p) (B : Bounds) :
    ∃ A : ℝ, 0≤A ∧ ∀ c, suitable c B → 2≤c.genus → ∀ p, point c p →
      (2*(c.genus:ℝ)-3)*h p ≤ c.degree*(A*cost c) := by
  have hp : 0<(B.degree:ℝ) := by exact_mod_cast B.pos
  obtain ⟨A,ha,t⟩ := tc B (1/B.degree) (by positivity)
  refine ⟨A,ha,?_⟩
  intro c hc _ p e
  have d : 0<(c.degree:ℝ) := by exact_mod_cast hc.2.2.2.1
  have u : (c.degree:ℝ)≤B.degree := by exact_mod_cast hc.2.2.2.2.1
  have cmp : 1/(B.degree:ℝ) ≤ 1/c.degree :=
    one_div_le_one_div_of_le d u
  have t' : ((2*(c.genus:ℝ)-3)/c.degree)*h p ≤ A*cost c := by
    apply le_trans _ (t c hc p e)
    apply mul_le_mul_of_nonneg_right _ (hn p)
    rw [show 2*(c.genus:ℝ)-3=2*c.genus-2-1 by ring,sub_div]
    linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ d,mul_comm (A*cost c)] at t'
  exact t'

/-- Uniform direct projection on x=s. The final argument is the sum of
the centre heights. The input l represents log 5. -/
theorem coordinate (tc : TheoremC point h) (hn : ∀ p, 0≤h p)
    (B : Bounds) (r : ℕ) (hr : 4≤r) :
    ∃ A : ℝ, 0≤A ∧ ∀ c, suitable c B → c.degree=2^r →
    RH c.genus 0 (2^r) (2*r) → ∀ p, point c p → ∀ H t m l : ℝ,
    H≤h p+t → c.formHeights.sum ≤ 2*m+2*r*t+r*l →
    (2^r*((r:ℝ)-2)-1)*(H-t) ≤
      (2:ℝ)^r*(A*(1+2*m+2*r*t+r*l+c.disc)) := by
  obtain ⟨A,ha,b⟩ := weighted tc hn B
  refine ⟨A,ha,?_⟩
  intro c hc d rh p e H t m l he hf
  have u := Fibres.table hr .line
  have g : 2≤c.genus := by
    have := (u.2.2 c.genus).mp rh
    have := u.2.1
    omega
  have factor : 2*(c.genus:ℝ)-3=2^r*((r:ℝ)-2)-1 := by
    have q : 2*(c.genus:ℤ)-3=2^r*((r:ℤ)-2)-1 := by
      unfold RH at rh
      linarith only [rh]
    exact_mod_cast q
  have f := b c hc g p e
  rw [d] at f
  push_cast at f
  rw [← factor]
  have pos : 0≤2*(c.genus:ℝ)-3 := by
    have : (2:ℝ)≤c.genus := by exact_mod_cast g
    linarith
  apply le_trans (mul_le_mul_of_nonneg_left (show H-t≤h p by linarith) pos)
  apply f.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ ha
  unfold cost
  linarith

end D19.Heights
