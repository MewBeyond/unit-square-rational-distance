import D19.BinaryRank
import D19.Picard
import D19.NoRoot

/-! Numerical Picard and saturation deductions. The representation of the
geometric classes, the homological comparison and the determinant law
are explicit inputs. Ranks use actual binary spans, including in the
four filtered quotients. -/

namespace D19.Picard
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option Elab.async false
open Complement (rank columns sums)

def frobenius (p : ℕ) : ℤ := ((p:ℤ)+1-(points p:ℤ))^2-4*p

theorem different_fields (x y : ℚ)
    (h : x^2+frobenius 7*y^2=frobenius 11) (r : 2*x*y=0) : False := by
  rw [frobenius,frobenius,traces.1,traces.2.1] at h
  norm_num at h
  rcases mul_eq_zero.mp r with e|e
  · have hx : x=0 := by simpa using e
    subst x
    have cert : NoRoot.valid (11,[3,0,-10])=true := by decide
    apply NoRoot.no_root _ cert y
    norm_num [NoRoot.value]
    linarith
  · subst y
    nlinarith [sq_nonneg x]

/-- Absolute covolume relative to the scaled basis. At the bottom the
node axes contain twice the integer lattice. Remaining cosets there are
exactly the binary subset sums. An invalid pivot returns zero. -/
def volume : ℕ → List Row → ℕ
  | 0, rs => 2^40 / (sums (rs.map Prod.fst)).toFinset.card
  | n+1, rs =>
    let p := pivot rs
    if lead p == 0 || rs.any (fun x => lead x % lead p != 0) then 0
    else (lead p).natAbs * volume n (rs.map (reduce p))

theorem volume_rule (n : ℕ) (rs : List Row)
    (ok : (eliminate n rs).1.length=n) :
    volume n rs = (eliminate n rs).1.prod.natAbs * (2^40 / 2^(eliminate n rs).2) := by
  induction n generalizing rs with
  | zero =>
    rw [volume,Complement.rank_correct,eliminate]
    simp
  | succ n ih =>
    simp only [eliminate,volume] at ok ⊢
    split at ok
    · simp at ok
    · rename_i h
      simp only [List.length_cons,Nat.succ.injEq] at ok
      rw [if_neg h,if_neg h,ih _ ok,List.prod_cons,Int.natAbs_mul,mul_assoc]

theorem volume_value : volume 8 rows = 2^37 := by
  rw [volume_rule 8 rows (by rw [reduction]; rfl),reduction]
  decide

def size (ms : List ℕ) := 2^rank (columns ms)

theorem size_eq (ms : List ℕ) : size ms=(sums (columns ms)).toFinset.card :=
  (Complement.rank_correct _).symm

def graded := size [0]*size [1,2,4,8]*size [3,5,6,9,10,12]*size [7,11,13,14]

theorem boundary_size : graded = 2^192 := by
  unfold graded size
  simp only [Complement.first,Complement.second,
    Complement.third,Complement.fourth]
  decide

def conjugateNode (p : Label) : Label :=
  if p.1=4 then p else (p.1,rep (p.2 ^^^ inertia (3-p.1)) (inertia p.1))

def fixedNodes := nodes.filter (fun p => conjugateNode p == p)

def fixedCharacters :=
  [(14,9),(13,6),(11,6),(7,9),(15,9),(15,6)].filter (fun p => χ p.1 p.2 == 1)

theorem galois_count :
    nodes.all (fun p => nodes.contains (conjugateNode p) &&
      conjugateNode (conjugateNode p) == p) = true ∧
    fixedNodes.length=8 ∧ fixedCharacters=[(15,9),(15,6)] := by decide +kernel

/-- The fields encode product decomposition, good ordinary specialization,
Galois permutations, intersection theory in the scaled basis and the two
homology computations. In particular no rank, index or discriminant of
the Picard lattice is fixed in advance. -/
structure Input where
  geom : ℕ
  rationalRank : ℕ
  endRank : ℕ
  index : ℕ
  disc : ℤ
  h₁ : ℕ
  defect : ℕ
  boundary : ℕ
  cmSpecialization : endRank≠1 → ∃ x y : ℚ,
    x^2+(frobenius 7:ℚ)*y^2=frobenius 11 ∧ 2*x*y=0
  product : geom=nodes.length+2+(elliptic.length-1)*endRank+2
  galois : 2*rationalRank=nodes.length+fixedNodes.length+2+2*fixedCharacters.length
  determinant : ∀ v : ℕ, volume 8 rows = v → 2^50*index^2*disc= -(v:ℤ)^2
  relative : h₁+geom = nodes.length+rows.length+3+defect
  smith : 2 ∣ index → 0<defect
  complex : h₁+(16-1)+boundary=15*16
  initial : ∀ t : ℕ, graded=t → t≤2^boundary

theorem rank_formula (d : Input) :
    d.endRank=1 ∧ d.geom=48 ∧ d.rationalRank=27 := by
  have h : d.endRank=1 := by
    by_contra e
    obtain ⟨x,y,a,b⟩ := d.cmSpecialization e
    exact different_fields x y a b
  refine ⟨h,?_,?_⟩
  · rw [d.product,h,parity.1,traces.2.2.2.2.2.1]
    rfl
  · have v := d.galois
    rw [parity.1,galois_count.2.1,galois_count.2.2] at v
    simp only [List.length_cons,List.length_nil] at v
    omega

theorem no_defect (d : Input) :
    d.h₁=33 ∧ d.boundary=192 ∧ d.defect=0 ∧ ¬ 2 ∣ d.index := by
  have lo := d.initial _ boundary_size
  rw [Nat.pow_le_pow_iff_right (by decide : 1<2)] at lo
  have h := d.relative
  rw [(rank_formula d).2.1,parity.1,parity.2.2.1] at h
  have c := d.complex
  refine ⟨by omega,by omega,by omega,?_⟩
  intro t
  have := d.smith t
  omega

theorem odd_saturated (n : ℕ) (odd : ¬2 ∣ n) (k : ℕ) (h : n ∣ 2^k) : n=1 := by
  have co : n.Coprime 2 := by
    have a := Nat.gcd_dvd_left n 2
    rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right n 2) with r|r
    · exact r
    · rw [r] at a
      exact False.elim (odd a)
  exact Nat.eq_one_of_dvd_coprimes (co.pow_right k) (dvd_refl _) h

theorem saturation (d : Input) :
    d.geom=48 ∧ d.rationalRank=27 ∧ d.index=1 ∧ d.disc= -2^24 := by
  have t := d.determinant _ volume_value
  push_cast at t
  have e : (d.index:ℤ)^2*d.disc= -2^24 := by
    rw [mul_assoc] at t
    linarith
  have dd : (d.index:ℤ) ∣ 2^24 :=
    ⟨-(d.index:ℤ)*d.disc,by linear_combination e⟩
  have u : d.index ∣ 2^24 := by exact_mod_cast dd
  have i := odd_saturated d.index (no_defect d).2.2.2 24 u
  rw [i] at e
  exact ⟨(rank_formula d).2.1,(rank_formula d).2.2,i,by simpa using e⟩

end D19.Picard
