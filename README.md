# Rational distances to a square

由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成

[Read the paper](paper/square.pdf) · [Main Lean statements](D19.lean) · [Symbolic checks](audit/run.py) · [Height calculator](audit/bounds.py) · [Proof map](paper/verification.tex)

Guy's D19 asks whether a point in the plane can have rational distances from all four vertices of the unit square. This work gives geometry, classifications in specified degrees, and arithmetic bounds. **The existence question remains open in this work.** We work in characteristic zero. Curve counts are geometric and use the genus of the normalization. Recent preprints and separate formal developments are used as external inputs.

## Abstract and main theorems

**Theorem 1.** For $r\ge 4$ distinct rational centres, the resolved grid is minimal of general type and algebraically quasi-hyperbolic. Under [V] and [C] the curves of genus at most one have total canonical degree at most $(r-3)2^r\cdot10^{597}$. The square has $32$ affine nodes and two simple elliptic points at infinity on the four-quadric model, and $40$ nodes on the $(2,4)$ model. On the common resolution $(K^2,c_2,\chi,p_g,q)=(8,64,6,5,0)$. The difference $K^2-c_2$ is positive exactly for $r\ge 9$ and the nodal growth test is positive exactly for $r\ge 6$. For $r=4$ all positive-order regular symmetric differentials vanish.

**Theorem 2.** On the resolved square the geometric Picard lattice has rank $48$ and discriminant $-2^{24}$. Through canonical degree six there are exactly $80$ rational and $50$ genus-one curves. Including all low-genus lifts of plane curves of degree at most two and grid images of bidegree at most $(2,2)$ gives $80$ and $138$ respectively. None yields a solution of D19. Exactly $40$ rational curves on the affine signed square have at most two points missing on their smooth completions. Each fixed plane curve over $\mathbb{Q}$ of degree at most five contains only finitely many such points. The same finiteness holds for signed points on every curve of canonical degree at most eight. For $r\ge 7$ all low-genus curves outside the node fibres lie over at most two lines or circles. For six centres a hyperbola can carry infinitely many solutions.

**Theorem 3.** For geometrically integral curves of geometric genus at least two over number fields of bounded degree, [C] gives a height bound linear in presentation height and log root discriminant at bounded complexity. This applies to bounded-degree curves and high-genus pencil components. Each fixed curve has finitely many rational points. The constant in [C] is ineffective. Effective and numerical bounds use [V] and [M] separately. Under [V] and the geometric degree bound, all D19 solutions with denominator primes in a given finite set have effectively bounded height. The curve estimate alone gives no surface-wide finiteness statement.

## Which surface and which curves?

The four distance equations define the model in projective six-space with coordinates $[X:Y:a:b:c:d:T]$.

$$
\begin{aligned}
a^2 &= X^2+Y^2, & b^2 &= (X-T)^2+Y^2,\\
c^2 &= X^2+(Y-T)^2, & d^2 &= (X-T)^2+(Y-T)^2 .
\end{aligned}
$$

Forgetting $X,Y$ gives the following model in projective four-space.

$$
a^2-b^2-c^2+d^2=0,\qquad
(a^2-b^2+T^2)^2+(a^2-c^2+T^2)^2=4a^2T^2.
$$

The two points at infinity of the first model with all four distances zero have elliptic exceptional curves of self-intersection $-4$. The second model contracts the eight boundary conics instead. This accounts for the difference between the two singular loci. The [full automorphism group](paper/models.tex) of the resolution has order 128. Independent sign changes and the eight symmetries of the square generate it.

For $r$ distinct rational centres let $n=2^{r-2}$. The grid description works also for collinear centres if the plane coordinates are retained.

$$
K^2=2n(r-3)^2,\qquad c_2=n(r^2-3r+12),\qquad
\chi=\frac{n}{4}(r^2-5r+10),\qquad p_g=\chi-1,\qquad q=0.
$$

For the square, both of the [Bruin–Thomas–Várilly-Alvarado](https://arxiv.org/abs/1912.08908v3) lower bounds are nonpositive. The proof of vanishing uses the highest differential component on a product of genus-five curves. Quasi-hyperbolicity for four and five centres uses the independent geometric Proposition 14.2 of [V]. The contact estimate still restricts low-genus curves. With nonconstant projection degrees $a,b$ on the normalization, at least $\max(a,b)+4-4g$ points visit equal-label crossings with at least one projection simple.

The [geometric degree estimate](paper/jetbound.tex) uses the Witt-jet arguments of [V] and [C]. For a four-centre quotient we count intersections with a general fibre of each ruling. Weighted local lengths and a Bézout bound give [83 terms](D19/JetSlice.lean) evaluated in the Lean kernel and checked independently by [exact arithmetic](audit/jets.py). Write $d_{\ast}=10^{597}$. Then

$$
\sum_{C\colon H C > 0,\ H C > 2500000(2g(C)-2)} H C\le 2^{r+1}d_{\ast}.
$$

Here $H$ is the pullback of the grid class of bidegree $(1,1)$. The total canonical degree of all curves of geometric genus at most one is at most $(r-3)2^r d_{\ast}$, hence $16d_{\ast}$ for the square. The sum of the degrees of their distinct curve images in the grid quadric is at most $2d_{\ast}+5$, independently of $r$. These bounds are too large for direct enumeration.

| Curves on the smooth square | Canonical degree | Genus 0 | Genus 1 |
| --- | ---: | ---: | ---: |
| Exceptional over affine nodes and the eight boundary conics | 0 | 40 | 0 |
| Diagonals and circumcircle | 2 | 24 | 0 |
| Ten marked fibres, side lines, midlines and vertex circles | 4 | 0 | 50 |
| Orbit over a plane sextic | 4 | 16 | 0 |
| All remaining low-genus curves through degree six | ≤6 | 0 | 0 |
| Further curves over nonreal circles, other conics and eight plane quartics | 8 | 0 | 88 |

The last row has a separate restriction on the image. The [degree-eight result](paper/octics.tex) is arithmetic. Any curve with infinitely many affine signed rational points must have canonical degree divisible by four and at least twelve. We give no exhaustive list in arbitrary degree. The plane, the grid and the canonical embedding measure degree differently. The result on [plane curves of degree at most five](paper/five.tex) concerns **one fixed curve at a time**, with coefficients in $\mathbb{Q}$, including reducible curves. Finiteness also holds on every fixed [image with both grid projection degrees at most three](paper/third.tex). This covers additional sextics. The quintic argument uses [projection from a double vertex](paper/fivegrid.tex), the two square direction functions and [degree-seven coefficient matrices](audit/quintic_single.py).

There is a second exhaustive count with **no degree cutoff**. Exactly 40 rational curves on the affine signed square have at most two missing points on their smooth completions. Each has two. They lie over the diagonals, the circumcircle and the sextic. The [proof](paper/ends.tex) uses the cyclic cover of the triangle orbifold of signature $(2,4,\infty)$ and [counts fixed points on a finite projective line](D19/Cusps.lean).

## Seven or more centres

The [classification](paper/many.tex) is exhaustive for $r\ge 7$. The [seven-centre case](paper/seven.tex) uses uniformization, a count of geodesic arcs and binary quartic invariants. Eight or more centres admit a shorter argument by ramification and genus defect. Adjoin the point at infinity to the centres. A line or circle qualifies if reflection or inversion has at most two nonfixed orbits meeting this set. Zero or one gives rational components, two give genus-one components. There are at most two images for seven to nine centres and at most one from ten onwards. Each bound is attained with infinitely many rational-distance points. The threshold is sharp. For six centres $\pm(1/2,1/2),\pm(1/40,5),\pm(1/72,9)$ the hyperbola $xy=1/8$ carries [infinitely many solutions](D19/Hyperbola.lean).

Run `python audit/many.py` for the two-axis example or repeat `--centre x y` for each of your own rational centres. The program reports geometric components and tests constant square conditions over the rationals. For general genus-one inputs it leaves the rational point and rank questions open.

## What is uniform?

For a smooth geometrically integral projective curve of genus at least two, degree $N\le N_0$, cut out scheme-theoretically by forms $F_i$ over a number field $K$, the empty marking in [C] gives

$$
h(P)\le \frac{N}{2g-3} A\left(1+\sum_i h(F_i)+\frac{\log|\operatorname{Disc} K|}{[K:\mathbb Q]}\right).
$$

The factor $N/(2g-3)$ is at most $N_0$. For the smooth coordinate section of the square it equals $16/31$. Here $A$ depends on upper bounds for field degree, dimension, curve degree, number of equations and their degrees. Its value in [C] is ineffective. The paper transfers this bound to Chow heights, including singular points without a rational branch. It gives a computable alternative under [V] and a closed numerical formula under [M]. The height of a moving parameter or equation stays in the estimate. Northcott gives finiteness on each fixed curve, and on unions with bounded total height cost in a fixed ambient space.

| General pencil member for the square | Geometric components | Genus per component |
| --- | ---: | ---: |
| Isotropic ruling over $\mathbb Q(i)$ | 1 | 5 |
| Cartesian coordinate | 1 | 17 |
| Slope through a vertex | 2 | 5 |
| Circle about an unmarked rational point | 1 | 25 |
| Circle about a vertex | 2 | 9 |

The [surface argument](paper/heights.tex) bounds the list of plane images of signed curves with infinitely many rational points. Their number $m$ satisfies $4m\le d_{\ast}$ and their plane degrees are at least six and sum to at most $2d_{\ast}$. Under [L] as well, put $B=\operatorname{ack}(23,5)$. We then have $4m\le B$, with at most

$$
\left\lfloor\frac{B-4m}{16}\right\rfloor +16(d_{\ast}-4m)^2
$$

solutions off these images. The argument leaves open the possibility that this list is nonempty.

A [moving-centre supplement](paper/moving.tex) uses [V, Theorem A] in higher dimensions and [Parent's torsion bound](https://arxiv.org/abs/alg-geom/9611022). Outside the union of affine signed curves with infinitely many $K$-points, for $[K:\mathbb Q]\le d_0$ it gives

$$
h_{\rm aff}(P)\le C(r,d_0)\left(1+\sum_j h([1:p_j:q_j])\right)
+(8d_{\ast}+2)\frac{\log|\operatorname{Disc} K|}{[K:\mathbb Q]}.
$$

The coefficient $C(r,d_0)$ is computable under those inputs. It has not been evaluated. The omitted union may depend on the number field.

### Denominator primes on the square

A [second application of the surface theorem](paper/radical.tex) gives a bound for **every** D19 solution over the rationals. If $b$ is the least positive common denominator of $x,y$, then

$$
\log b\le h_{\rm aff}(P)\le C(1)+4\cdot10^{597}\log\operatorname{rad}(b).
$$

Here the radical is the product of the distinct prime divisors. The constant is computable under [V] and the geometric inputs. Fixing a finite set of allowed primes therefore gives an effective finite search. Arbitrary denominator primes remain uncontrolled. The proof applies the truncated inequality on the surface and again on its residual curves, using the two-end classification to handle log canonical degree zero or less.

## Proof boundaries

The [formal theorem register](D19.lean) includes the three statements above verbatim as documentation. The types underneath state the verified deductions and their hypotheses. The [proof map](paper/verification.tex) identifies the rest of each proof.

- Lean checks the coordinate substitutions and symmetries, Jacobian dependencies and chart cardinalities, blow-up algebra, Chern and genus arithmetic, symmetric differential inequalities, discrete second moments, the geometric degree deduction, finite incidence calculations, rational obstructions and height deductions.
- The paper constructs the geometric models, identifies divisor and cohomology data, and derives the reductions to finite computations. The large resultants and several geometric eliminations use independent exact Python calculations.
- Structures such as `Resolution`, `Bridge`, `Jet.Reduction`, `Extremal.FibreInput`, `Picard.Input`, `Census.Charts`, `Census.Descent`, `SmallPlane.Atlas` and `Heights.Atlas` make those interfaces explicit. The scheme-theoretic arguments and cited theorems are outside this Lean development. Passing the dependency check does not remove these parameters.
- The collector checks all declarations imported from local modules, including private ones, allowing only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce

Use the pinned Lean and mathlib release in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). With Elan, Python 3.12 and Tectonic 0.17 installed, run these commands from the repository root in a POSIX shell. In PowerShell use `$env:LEAN_NUM_THREADS="2"` for the first line.

```sh
export LEAN_NUM_THREADS=2
lake exe cache get
lake --wfail build
lake env lean -j2 -DwarningAsError=true audit/Kernel.lean
python -m pip install -r requirements.txt
python audit/run.py
python audit/release.py
```

Lake in the pinned toolchain uses `LEAN_NUM_THREADS`. Its `build` command does not accept the Lean compiler's `-j2` option. The Python checks run serially with assertions enabled. The release check validates the sources, statement copies and distributed PDF. To recompile the paper in a temporary directory and check the fresh log and rendered pages as well, run `python audit/release.py --typeset`. Tectonic needs its standard bundle, including the Fandol fonts. The build uses [pdfmap.py](audit/pdfmap.py) to supply missing Unicode maps without changing the drawing instructions. The audit checks all pages with two independent text extractors and compares the fresh renderings with the distributed copy.

### Height examples

```sh
python audit/bounds.py --line 1 0 -2
python audit/bounds.py --line 1 0 -1/2
python audit/bounds.py --circle 0 0 -3
python audit/bounds.py --conic 0 1 0 0 0 -1
python audit/bounds.py --plane 1 0 0 0 1 0 0 0 0 0 0 0 0 0 -1
python audit/bounds.py --chow 4 8 100
```

The first two lines distinguish $x=2$ from the midline. The circle input gives the coefficients of $x,y,1$ after $x^2+y^2$. The conic takes $x^2,xy,y^2,x,y,1$. General plane input lists every coefficient by decreasing total degree and then decreasing exponent of $x$. The plane mode removes repeated factors. It can certify the bound for all points when the centres contain a square of rational side length and each rational factor has degree at most five or both grid projection degrees at most three. With seven or more centres it also tests the possible line and circle factors. Otherwise the output retains the high-genus condition. Repeating `--centre x y` replaces the default square for the line, circle and general plane modes. For `--chow` supply ambient dimension, degree bound and an upper bound on the largest absolute primitive integral Chow coefficient. The program uses [M] and prints powers symbolically. Even the first example is far beyond practical enumeration.

## External inputs

- [CTZ, Section 7](https://arxiv.org/abs/2403.02030v2) gives the general-type and product-quotient background.
- [C, Theorem C](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/paper.pdf) is the OpenAI Family 383 marked-curve inequality.
- [V, Proposition 14.2 and Theorem A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) give separate geometric and effective arithmetic inputs.
- The independent Alpöge–Anonymous–Claude results used are [M, plane heights](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/Statements/MordellPlaneCurvesProved.lean), [U, uniform counts](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/03-effective-mordell-skolem-ridout/src/Statements/UniformMordellCountSharpProvedC.lean) and [L, a surface cover](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/04-bombieri-lang-heights-hypersurfaces/src/Statements/UniformBombieriLangProved.lean). These are external statements from another Lean toolchain. This project does not rebuild those proofs.
