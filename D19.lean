import D19.Radical
import D19.ThroughEight
import D19.LocalTypes
import D19.Fibres
import D19.Moving
import D19.Hyperbola
import D19.QuinticGrid
import D19.Automorphisms

/-! Main theorem register. This file links the paper to the formal deductions.
All algebro-geometric and height inputs are parameters. See the proof map. -/

namespace D19

/-- For $r\ge 4$ distinct rational centres, the resolved grid is minimal of general type and algebraically quasi-hyperbolic. Under [V] and [C] the curves of genus at most one have total canonical degree at most $(r-3)2^r\cdot10^{597}$. The square has $32$ affine nodes and two simple elliptic points at infinity on the four-quadric model, and $40$ nodes on the $(2,4)$ model. On the common resolution $(K^2,c_2,\chi,p_g,q)=(8,64,6,5,0)$. The difference $K^2-c_2$ is positive exactly for $r\ge 9$ and the nodal growth test is positive exactly for $r\ge 6$. For $r=4$ all positive-order regular symmetric differentials vanish. -/
theorem theorem1 {C : Type*} (X : Surface C) (r : ℕ) (hr : 4≤r)
    (s : Resolution r) (B : Bridge X r s) :
    Fintype.card Aut.Code=128 ∧
    (∀ {k : Type*} [Field k] [CharZero k] {A : Aut.Space k → Aut.Space k},
      Aut.Normal A → ∃! c : Aut.Code, A=Aut.action c) ∧
    (∀ {k : Type*} [Field k] (c : Aut.Code), Nonempty (Aut.Normal (Aut.action (K:=k) c))) ∧
    X.bigCanonical ∧ X.AQH ∧ (¬ ∃ c, s.rationalSmooth c ∧ s.self c= -1) ∧
    s.k=K2 r ∧ s.e=euler r ∧ s.hol=chi r ∧ s.pg=genusP r ∧ s.q=0 ∧
    (K2 r > euler r ↔ 9 ≤ r) ∧ (0 < btvNumerator r ↔ 6 ≤ r) ∧
    (∀ {k : Type*} [Field k] [CharZero k] {i h : k}, i^2= -1 → h^2=2 →
      Square.Counts k ∧ Square.LocalTypes i) ∧
    (∀ m : ℤ, 3≤m → rr108 m+40*local108 m<0) ∧
    (∀ m : ℤ, 2≤m → 108*trace48 m<48*40*obstruction108 m) ∧
    (∀ {K V : Type*} [Field K] [Zero V] {m : ℕ}, 0<m →
      (∀ s : V, s≠0 → Nonempty (Extremal.FibreInput K m)) → ∀ s : V, s=0) ∧
    (∀ {C' C₄ : Type*} (G : Jet.Grid C') (Y : Jet.Grid C₄),
      Jet.Forget G Y r → Jet.Simultaneous Y →
      Jet.SumBound G (2^(r+1)*Jet.cutDegree) ∧ (Jet.exceptional G).Finite ∧
      {c | G.genus c ≤ 1}.Finite ∧
      ∀ k : C' → ℕ, (∀ c, 2*k c=(r-3)*G.H c) → ∀ s : Finset C',
        (∀ c ∈ s, G.genus c ≤ 1) → ∑ c ∈ s, k c ≤ (r-3)*2^r*Jet.cutDegree) ∧
    nodes 4=40 ∧ K2 4=8 ∧ euler 4=64 ∧ chi 4=6 ∧ genusP 4=5 ∧ ¬ K2 4>euler 4 := by
  obtain ⟨big,aqh,minimal,hk,he,hχ,hp,hq⟩ := minimal_AQH hr s B
  refine ⟨Aut.count,Aut.complete,Aut.normal,big,aqh,minimal,hk,he,hχ,hp,hq,chern_threshold r hr,btv_threshold r hr,
    fun hi hh => ⟨Square.counts hi hh,Square.types hi⟩,square_btv_negative,trace_deficit,Extremal.vanish_four,?_,square_data⟩
  intro C' C₄ G Y F R
  obtain ⟨sums,exc,fin⟩ := Jet.total_degree hr F R
  exact ⟨sums,exc,fin,Jet.low_canonical sums⟩

open Conics in
/-- On the resolved square the geometric Picard lattice has rank $48$ and discriminant $-2^{24}$. Through canonical degree six there are exactly $80$ rational and $50$ genus-one curves. Including all low-genus lifts of plane curves of degree at most two and grid images of bidegree at most $(2,2)$ gives $80$ and $138$ respectively. None yields a solution of D19. Exactly $40$ rational curves on the affine signed square have at most two points missing on their smooth completions. Each fixed plane curve over $\mathbb{Q}$ of degree at most five contains only finitely many such points. The same finiteness holds for signed points on every curve of canonical degree at most eight. For $r\ge 7$ all low-genus curves outside the node fibres lie over at most two lines or circles. For six centres a hyperbola can carry infinitely many solutions. -/
theorem theorem2 :
    (∀ d : Picard.Input, d.geom=48 ∧ d.rationalRank=27 ∧ d.index=1 ∧ d.disc= -2^24) ∧
    (∀ {C : Type*} (X : Census.Data C), Census.Charts X →
      (Census.early X 0).ncard=80 ∧ (Census.early X 1).ncard=50 ∧
      (Census.listed X 0).ncard=80 ∧ (Census.listed X 1).ncard=138 ∧
      ∀ c ∈ Census.listed X 0 ∪ Census.listed X 1, X.points c=∅) ∧
    (∀ {C : Type*} (X : Census.Data C) (A : Census.Charts X) (ends : C → ℕ),
      Ends.Incidence A ends → (Ends.short X ends).ncard=40 ∧
      ∀ c ∈ Ends.short X ends, ends c=2 ∧ X.points c=∅) ∧
    (∀ {C : Type*} (X : Census.Data C) (D : Census.Descent X), ∀ c,
      D.overQ c → X.κ c=8 → 5≤X.plane c → 2≤X.genus c) ∧
    (∀ {C : Type*} (X : Census.Data C), Census.Charts X → Census.Descent X →
      Census.Faltings X → ∀ A : SmallPlane.Atlas,
      (∀ F lo hi, SmallPlane.Faltings (A F lo hi)) → ∀ c, X.κ c≤8 → (X.points c).Finite) ∧
    (∀ {K : Type*} [Field K] [CharZero K] (V : Eight.Visits),
      Eight.Geometry V K → V.a=1 ∧ V.b=1) ∧
    (∀ V : Many.Visits, V.a=1 ∧ V.b=1) ∧
    (∀ k g : ℕ, 4+2^k*(2*k)=4*g+4*2^k →
      (g≤1 ↔ k≤2) ∧ (k≤2 → g=if k=2 then 1 else 0)) ∧ Cross.solutions.Infinite ∧
    Hyperbola.points.Infinite ∧
    (∀ {K : Type*} [Field K] [CharZero K] {i : K}, i^2= -1 →
      ∀ x y : ℚ, Third.right i ((x:K)+i*y)=0 → False) ∧
    (∀ {K : Type*} [Field K] [CharZero K] {i : K}, i^2= -1 →
      ∀ (x y : ℚ) (r : K), r=(x:K)+i*y → r≠0 →
      r^8*(r^2-1)^8*(3*r^2+1)^2=0 → r^2=1) ∧
    (∀ {K : Type*} [Field K] [CharZero K] {i : K}, i^2= -1 →
      ∀ (x y a b : ℚ) {U V : K}, U=(x:K)+i*y → V=(a:K)+i*b → U≠0 →
        V^2=2*(U^4+1) → U^2=1 ∨ U^2= -1) ∧
    (∀ n, Five.Certificate n → False) ∧
    (∀ {K : Type*} [Field K] (z T : K),
      let D := z+(1-z)*T^2
      let W := z+(1-z)*T
      z*(D-2*W)^2+(1-z)*(D-2*T*W)^2=D^2) ∧
    Higher.Certified ∧ Biquadratic.Certified ∧ Picard.Certified ∧ Canonical.Certified ∧
    QuarticCases.Certified ∧ Octic.Certified ∧
    DegreeSix.selected 0 ++ DegreeSix.selected 11 ++ DegreeSix.selected 22 ++ DegreeSix.selected 33 =
      DegreeSix.answer ∧
    (∀ {g b : ℤ}, 4*(g-1)=4*(-4+b) → b=5 ∨ b=6 ∨ b=7 → g=b-3 ∧ 2≤g ∧ g≤4) ∧
    (∀ {K : Type*} [Field K] [CharZero K], PlaneCubic.Incidence K → False) ∧
    (∀ A : SmallPlane.Atlas, (∀ F lo hi, SmallPlane.Faltings (A F lo hi)) →
      ∀ F : SmallPlane.Equation, 1≤F.totalDegree → F.totalDegree≤5 → (SmallPlane.onPlane F).Finite) ∧
    Graphs.found.length=21 ∧
    graphReps.all (fun w => graphCheck w.1) = true ∧
    ordinaryReps.all (fun w => ordinCheck w.1) = true ∧
    uniqueCount true graphReps=320 ∧ uniqueCount false ordinaryReps=197 ∧
    uniqueCount false dualReps=138 ∧
    Graphs.number 2 2 * (16/2) + 32 + 8 = 64 ∧
    Graphs.number 4 4 * (16/4) + Graphs.number 4 8 * (16/8) +
      (survivors.map (fun w => w.2 * (if w.1.1 == [0,1] then 2 else 1))).sum * 4 + 8+2=106 ∧
    (∀ g h n b : ℤ, RH g h n b → 0<n → 0≤h → 0≤b →
      (g≤1 ↔ (h=0 ∧ b≤4) ∨ (h=1 ∧ b=0))) ∧
    (∀ g a b u v j : ℤ, a+4-4*g≤u → b+4-4*g≤v → u≤j → v≤j →
      max a b + 4-4*g≤j) ∧
    (∀ p : Affine.PlanePoint, {s | Affine.forget s=p}.ncard=16) ∧
    (∀ (p : Point ℚ),
      p.known → p.onX → p.t=1 → False) := by
  refine ⟨Picard.saturation,fun _ => Census.totals,fun _ _ _ => Ends.census,
    fun _ => Census.high_eight,
    fun _ => Census.through_eight,Eight.graph,Many.graph,fun _ _ => Many.graph_lifts,Cross.infinite,Hyperbola.infinite,
    Third.obstruction,Third.gcd_root,GaussianQuartic.obstruction,
    fun _ => Five.rule,Five.conic,Higher.certified,Biquadratic.certified,Picard.certified,Canonical.certified,
    QuarticCases.certified,Octic.certified,
    DegreeSix.check,Pencil.ramification,
    PlaneCubic.no_incidence,SmallPlane.through_five,Graphs.classification.1,graph_exclusions,ordinary_exclusions,
    orbit_sizes.1,orbit_sizes.2.1,orbit_sizes.2.2,?_,?_,
    fun _ _ _ _ => branch_test,square_contact,Affine.lift_count,fun _ => Point.excludes⟩
  · rw [Graphs.totals.1]
  · rw [Graphs.totals.2,dual_survivors]; decide

open Heights in
/-- For geometrically integral curves of geometric genus at least two over number fields of bounded degree, [C] gives a height bound linear in presentation height and log root discriminant at bounded complexity. This applies to bounded-degree curves and high-genus pencil components. Each fixed curve has finitely many rational points. The constant in [C] is ineffective. Effective and numerical bounds use [V] and [M] separately. Under [V] and the geometric degree bound, all D19 solutions with denominator primes in a given finite set have effectively bounded height. The curve estimate alone gives no surface-wide finiteness statement. -/
theorem theorem3 {P : Type*} {point : Presentation → P → Prop} {h : P → ℝ}
    (tc : TheoremC point h) (hn : ∀ p, 0 ≤ h p) (north : Northcott h) (B : Bounds) :
    (∀ {T : Type*} {S : Set T} {h' δ R : T → ℝ}, Northcott h' →
      (∀ p ∈ S, 0 ≤ δ p) → (∀ p ∈ S, 0 ≤ R p) → Radical.Reduction S h' δ R Jet.cutDegree →
      (∃ C : ℝ, ∀ p ∈ S, h' p ≤ C+4*(Jet.cutDegree:ℝ)*(δ p+R p)) ∧
      ∀ D : ℝ, {p | p ∈ S ∧ δ p+R p≤D}.Finite) ∧
    (∀ r : ℕ, 4≤r → ∀ F, Fibres.pieces F*Fibres.degree r F=2^r ∧ 2≤Fibres.genus r F ∧
      ∀ g, RH g 0 (Fibres.degree r F) (Fibres.branch r F) ↔ g=Fibres.genus r F) ∧
    (Fibres.genus 4 .ruling=5 ∧ Fibres.genus 4 .line=17 ∧ Fibres.genus 4 .slope=5 ∧
      Fibres.genus 4 .circle=25 ∧ Fibres.genus 4 .centred=9) ∧
    (∃ A : ℝ, 0≤A ∧ ∀ c, suitable c B → 2≤c.genus → ∀ p, point c p →
      (2*(c.genus:ℝ)-3)*h p ≤ c.degree*(A*cost c)) ∧
    (∀ r : ℕ, 4≤r → ∃ A : ℝ, 0≤A ∧ ∀ c, suitable c B → c.degree=2^r →
      RH c.genus 0 (2^r) (2*r) → ∀ p, point c p → ∀ H t m l : ℝ,
      H≤h p+t → c.formHeights.sum ≤ 2*m+2*r*t+r*l →
      (2^r*((r:ℝ)-2)-1)*(H-t) ≤ (2:ℝ)^r*(A*(1+2*m+2*r*t+r*l+c.disc))) ∧
    (∃ A : ℝ, 0≤A ∧ ∀ c, suitable c B → 2≤c.genus →
      (∀ p, point c p → h p ≤ B.degree*(A*cost c)) ∧ {p | point c p}.Finite) ∧
    (∀ {T R : Type*} {h' : R → ℝ} {base δ : T → ℝ} {family : T → Set R},
      Northcott h' → Atlas point h h' base δ family → Conclusion h' base δ family) ∧
    (∀ (stage : ℕ → Set Effective.Datum → Prop) (d : ℕ) (S : Set Effective.Datum),
      Effective.Reducible stage → stage d S →
      ∃ L : ℕ, ∀ p ∈ S, p.h ≤ L*p.cost) ∧
    (∀ (q : Effective.Plan) (S : Set Effective.Datum), Effective.Valid q S →
      ∀ p ∈ S, p.h ≤ q.bound*p.cost) ∧
    (∀ (eligible : Plane.Model → Prop) (m D d : ℕ) (η Δ l H : ℝ),
      Plane.EffectivePlane eligible → 0≤l → ∀ f : Fin m → ℝ, (∀ j, 0≤f j) →
      (∀ j, Plane.recover eligible D d η Δ l (f j)) → H ≤ ∑ j, f j →
      H ≤ m*(2*Plane.majorant D d η Δ + l)) ∧
    (∀ (eligible : Plane.Model → Prop) (n d : ℕ) (data norm six disc x H : ℝ),
      Plane.EffectivePlane eligible →
      Plane.projection eligible n d (n*(data+norm)) disc x → H≤x+data+six →
      H ≤ Plane.majorant n d (n*(data+norm)) disc+data+six) ∧
    (∀ (eligible : Plane.Model → Prop) (n d : ℕ) (η Δ t H c T : ℝ),
      Plane.EffectivePlane eligible → 1≤n → 1≤d → 0≤η → 0≤Δ →
      Plane.specialized eligible n d η Δ t → T ≤ t+H+c →
      T ≤ Plane.majorant n d η Δ+H+c) := by
  refine ⟨fun n a b r => ⟨Radical.uniform (le_trans (by decide) Jet.cut_min) a b r,
      Radical.fixed_primes n a b r⟩,
    fun _ => Fibres.table,Fibres.five,weighted tc hn B,coordinate tc hn B,
    ?_,fun north' a => chow_family tc hn north' a,
    fun _ _ _ red hs => Effective.uniform_effective red hs,fun q _ => Effective.compile q,
    fun _ _ _ _ _ _ _ _ => Plane.chow_bound,fun _ _ _ _ _ _ _ _ _ => Plane.pencil_bound,
    fun _ _ _ _ _ _ _ _ _ => Plane.any_component⟩
  obtain ⟨A,hA,u⟩ := uniform tc hn B
  refine ⟨A,hA,?_⟩
  intro c hc hg
  have b := u c hc hg
  exact ⟨b,fibre_finite north _ _ b⟩

/-- Quantitative surface supplement. The separate cover input is essential. -/
theorem surfaceSupplement {B : ℕ} (A : Affine.ListInput B) :
    (∀ m : ℕ, Affine.Orbits A m → m≤B/4 ∧ (Affine.outside A).Finite ∧
      (Affine.outside A).ncard ≤ 4*B^2*(B-4*m)) ∧
    (∀ (m d : ℕ) (U : Affine.Orbits A m), Affine.Costs U d →
      4*m ≤ d ∧ (Affine.outside A).ncard ≤ (B-4*m)/16+16*(d-4*m)^2) ∧
    (Affine.outside A).Finite ∧ (Affine.outside A).ncard ≤ 4*B^3 ∧
      ((Set.univ : Set Affine.PlanePoint).Finite →
        (Set.univ : Set Affine.PlanePoint).ncard ≤ 4*B^3) :=
  ⟨fun _ => Affine.refined A,fun _ _ => Affine.weighted,(Affine.sparse A).1,(Affine.sparse A).2,Affine.finite_ceiling A⟩


/-- The degree comparison, torsion exponent and moving surface bound.
The construction of the controlled incidence plan uses a separate input
in all positive dimensions. -/
theorem movingSupplement :
    (∀ r g H e a u : ℕ, 2≤g → H=e*a → 4*(g-1)=e*u →
      (2500000*(2*g-2)<H → a=1 ∨ 2^r*a≤2^(r+1)*Jet.cutDegree) →
      H ≤ 4*Jet.cutDegree*(2*g-2)) ∧
    (∀ n d D : ℕ, d≤D → Moving.Parent n d → n ∣ (Moving.torsionCap D).factorial) ∧
    (∀ (q : Effective.Plan) (S : Set Effective.Datum),
      Effective.Valid q S → Effective.Controlled (Jet.cutDegree) q →
      ∀ p ∈ S, p.h ≤ q.bound*(1+p.t)+(8*(Jet.cutDegree:ℝ)+2)*p.delta) :=
  ⟨fun _ _ _ _ _ _ => Jet.slope_all Jet.cut_min,fun _ _ _ => Moving.annihilator,
    fun q _ => Effective.moving_bound q⟩

end D19
