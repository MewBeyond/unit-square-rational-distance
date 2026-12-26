import D19.Eight

/-! Determine all fibre profiles at the two borderline projection
degrees. Odd visits become simple visits in the equality case. -/
namespace D19.Eight.Visits
open Finset
variable (V : Visits)

def flag (c p : ℤ) (i : Fin 8) : ℤ := if V.c i=c ∧ V.p i=p then 1 else 0
def number (c p : ℤ) := ∑ i, V.flag c p i

theorem nonnegative (c p : ℤ) : 0≤V.number c p := by
  apply sum_nonneg
  intro i _
  unfold flag
  split <;> norm_num

theorem off (ha : 3≤V.a) :
    ∑ i, (V.p i-V.c i) = 4-4*V.h := by
  obtain ⟨_,_,b,e,_⟩ := V.tight ha
  rw [sum_sub_distrib,← mass,e,b]
  ring

theorem cubic (ha : V.a=3) :
    V.spare=0 ∧ V.h=0 ∧ V.number 1 1=4 ∧ V.number 2 3=4 := by
  have s := V.energy_three ha
  obtain ⟨_,m,_,_,_,eq,r,_,t⟩ := V.tight (by omega)
  have z := V.genus
  have h : V.h=0 := by omega
  have localC (i : Fin 8) : V.c i=1 ∨ V.c i=2 := by
    have l := V.part i
    rw [ha] at l
    have := t i
    by_contra ht
    have q : 3≤V.c i := by omega
    nlinarith only [l,eq,r,h,q,sq_nonneg (V.c i-3)]
  have basic (i : Fin 8) : V.c i ≤ (V.p i-V.c i)+1 := by
    obtain ⟨_,_,_,_⟩ := V.counts i
    have := localC i
    omega
  have exactC (i : Fin 8) : V.c i=(V.p i-V.c i)+1 := by
    by_contra hn
    have s' : ∑ j, V.c j < ∑ j, ((V.p j-V.c j)+1) := by
      apply sum_lt_sum (fun j _ => basic j)
      exact ⟨i,mem_univ _,lt_of_le_of_ne (basic i) hn⟩
    rw [← mass,sum_add_distrib,V.off (by omega),sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul] at s'
    norm_num at s'
    omega
  have e1 : V.number 1 1 = ∑ i, (2-V.c i) := by
    apply sum_congr rfl
    intro i _
    have := exactC i
    unfold flag
    split <;> have := localC i <;> omega
  have e2 : V.number 2 3 = ∑ i, (V.c i-1) := by
    apply sum_congr rfl
    intro i _
    have := exactC i
    unfold flag
    split <;> have := localC i <;> omega
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mass] at e1 e2
  norm_num at e1 e2
  omega

/-- The unmatched visits form two pairs, each with distinct ends.
If two labels have two unmatched visits, the two pairs coincide in
their labels and give two extra double points. -/
structure Pairing (V : Visits) : Prop where
  at_most_two : ∀ i, V.p i-V.c i≤2
  parallel_cost : 2≤V.number 2 4 → 2≤V.spare

def Quartic : Prop :=
  V.spare=0 ∧
    ((V.h=1 ∧ V.number 2 2=8) ∨
     (V.h=0 ∧ V.number 3 4=1 ∧ V.number 1 2=1 ∧ V.number 2 4=1 ∧ V.number 2 2=5))

theorem quartic (ha : V.a=4) (pair : V.Pairing) : V.Quartic := by
  obtain ⟨_,m,_,_,_,eq,r,u,hits⟩ := V.tight (by omega)
  have h := V.genus
  have z := V.zero_le
  have localC (i : Fin 8) : V.c i≤3 := by
    have l := V.part i
    rw [ha] at l
    by_contra ht
    have q : 4≤V.c i := by omega
    nlinarith only [l,h,eq,r,q,sq_nonneg (V.c i-4)]
  have opts (i : Fin 8) :
      V.c i=1 ∧ V.p i=2 ∨ V.c i=2 ∧ V.p i=2 ∨
      V.c i=2 ∧ V.p i=4 ∨ V.c i=3 ∧ V.p i=4 := by
    obtain ⟨_,_,_,_⟩ := V.counts i
    have := pair.at_most_two i
    have := localC i
    have := hits i
    omega
  have s1 : (∑ _i : Fin 8, (1:ℤ)) =
      V.number 1 2 + V.number 2 2 + V.number 2 4 + V.number 3 4 := by
    simp only [number,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases opts i with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;> norm_num [flag,x,y]
  have s2 : V.mass =
      V.number 1 2 + 2*V.number 2 2 + 2*V.number 2 4 + 3*V.number 3 4 := by
    simp only [mass,number,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases opts i with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;> norm_num [flag,x,y]
  have s3 : V.energy = 4*V.number 1 2 + 4*V.number 3 4 := by
    simp only [energy,number,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases opts i with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;> norm_num [flag,x,y,ha]
  have s4 : (∑ i, (V.p i-V.c i)) =
      V.number 1 2 + 2*V.number 2 4 + V.number 3 4 := by
    simp only [number,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases opts i with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;> norm_num [flag,x,y]
  norm_num at s1
  rw [V.off (by omega)] at s4
  have := V.nonnegative 1 2
  have := V.nonnegative 2 4
  have cost := pair.parallel_cost
  have gs : V.h=0 ∨ V.h=1 := by omega
  have counts : V.number 3 4=0 ∨ V.number 3 4=1 := by omega
  unfold Quartic
  rcases gs with k|k <;> rcases counts with c|c <;> omega

end D19.Eight.Visits
