# Topic Map: `AutomorphicForms`, `PCurvature`, `Reciprocity`, and `ZilberPink` (`constantterm/gln`)

AI-written mathematical map by Claude Opus 5.5 (Anthropic) at effort high and Gemini 4 Carbon at high effort. Generated.

**Scope:** Four top-level folders of `constantterm/gln` at commit `2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474` (`index/topics.tsv`): `AutomorphicForms` (`107` topics, `7,839` files, `674,592` lines), `PCurvature` (`1` topic, `659` files, `71,715` lines), `Reciprocity` (`34` topics, `5,016` files, `1,680,255` lines), and `ZilberPink` (`1` topic, `939` files, `172,627` lines), totaling **143 topics and 2,599,189 indexed lines**. This document maps what each topic defines and proves, how its proofs proceed, and how it connects to the 29 `Results.*` challenge theorems assuming kernel validity; it does not perform an independent Lean kernel check.

## Methodology and priority scale

Sources used for every topic:

- the module texts themselves (the library has almost no module docstrings: in `PCurvature` and in `AutomorphicForms.GeneralLinear.Proofs` none of the modules has one), read through `tools/show.py` and by printing the top modules of each subfolder (`Main`, `Statement`, `Defs`, the roots of the import graph inside the topic);
- `modules.tsv`, `imports.tsv`, `decls.tsv`, `topics.tsv` of the index. The column `refs` of `decls.tsv` counts files that contain the *short* name of a declaration, so names such as `ext`, `mono`, `symm`, `map` receive tens of thousands of "references"; the lists `most_referenced` of `topics.tsv` are therefore not used to find main objects;
- `results.tsv` is not usable for the column `results_fed`: for 24 of the 29 theorems it records the line of the statement in `Challenge.lean` instead of the proof, and its lists of names come from short-name matching. The proofs of the 29 theorems were read instead (`Results/Main.lean` lines 109–294, `Results/Beyond.lean`, `Results/Definitions.lean`), and each topic's connection to them was traced through the declarations those proofs name. The aliases `ramanujan` (= `ramanujan_selberg`), `riemannForMotives` (= `purity_and_riemann_hypothesis` $\land$ `galois_to_automorphic` $\land$ `hasse_weil_smooth_proper`), `automorphyOfMotives` (= `galois_to_automorphic` $\land$ `hasse_weil_smooth_proper`), `grandRiemann` (= `riemann_hypothesis_standard_and_pairs` $\land$ `riemann_hypothesis_automorphic_and_sato_tate`) and `eigenvalueOneQuarter` (= `eigenvalue_one_quarter_implies_artin` $\land$ `artin_type_implies_artin`) are proved in `Results/Main.lean` lines 288–292 by `type_of%` from the other theorems; a topic that feeds one of the underlying theorems feeds the alias too.

Priority scale of the column `priority` in `MAP_5_AutomorphicForms_PCurvature_Reciprocity_ZilberPink.tsv`:

- **1**: primary theorem or apex proof step on a main route to the 29 `Results` theorems;
- **2**: major intermediate proof step on a route to the 29 `Results` theorems;
- **3**: supporting theory on such a route (analysis, local theory, or algebra used by a priority-1 or priority-2 topic);
- **4**: a statement layer (definitions restated from `Challenge.lean`, glue modules of a few hundred lines) on a route;
- **5**: everything else.

Line references are `module:line` in the library unless another file is named.

---

## Folder `PCurvature` (topic T071, 659 files, 71,715 lines)

### T071 `PCurvature`: the Grothendieck–Katz $p$-curvature conjecture

**What it builds.** A complete proof of Grothendieck's $p$-curvature conjecture and of Katz's conjecture on the Lie algebra of the differential Galois group, first for a linear system on the affine line over a number field and then, in the subfolder `GrothendieckKatz`, for vector bundles with integrable connection on smooth integral varieties over any field of characteristic zero. The proof on the line has four stages, visible in `PCurvature.Main`, `PCurvature.Conditional`, `PCurvature.ReductionToIrreducible.Main`, `PCurvature.Monodromy.Main` and `PCurvature.Frobenius.Main`:

1. *Reduction to irreducible Fuchsian systems with rational exponents* (`ReductionToIrreducible`, `KatzTheorems`). A system with vanishing $p$-curvature for almost all $p$ is put in the normal form `Sys.Flat`; by Katz's local theorems (regular singularities and rational exponents follow from vanishing $p$-curvature, `KatzTheorems.Main`: `Sys.Flat.tame`) it is `Sys.Tame`; an induction on the rank through irreducible subquotients (`Reduce.algebraic_of_irred`) reduces the statement to `IrreducibleCase` (`ReductionToIrreducible.Main:9`): every flat, irreducible, tame system over $\mathbb C$ has an algebraic fundamental matrix.
2. *Algebraic monodromy* (`Monodromy`, `Hull`, `ZeroEstimate`, `UniversalBoxes`, `GaussianExtension`, `VectorBundles`). For a flat irreducible tame system the monodromy preserves a structure over a number field $E\subset\mathbb C$ (`Monodromy.algebraic`, `Monodromy.Main:79`). The proof is a transcendence argument of Siegel–Bombieri type: one assumes a polynomial relation fails at a point, forms large spaces ("hulls", `Hull.Statement:42`) of vectors of algebraic integers of small house that approximate jets of solutions on polydiscs ("boxes"), bounds their dimension from above by a zero estimate (`Zero.estimate`, `ZeroEstimate.Main:11`: rank at most $(1-c)(wN)^n$) and from below by `Hull.TheoremK`, a three-part statement on how hulls behave under an ultrafilter limit (`PartOne`), under Galois conjugation of the coefficients (`PartTwo`: dimensions and lattice lengths are unchanged up to $\varepsilon N^{|\sigma|}$) and under Frobenius at a prime $p$ (`PartThree`: the hull at level $pn$ is congruent modulo $\mathfrak p^{\lfloor hn\rfloor}$ to the Lucas transform of the hull at level $n$).
3. *Unit roots and purity of the Frobenius crystal* (`Frobenius`, `Units`, `TraceFormula`, `ConjugateConnections`). With algebraic monodromy the system descends to a Galois number field $F$ with a family of Galois-conjugate systems (`exists_conjugates`, `ConjugateConnections.Main:6`). At the primes that split in a fixed field, the reduction carries a Dwork Frobenius crystal (`Crystal`, `Frobenius.Defs:30`: an overconvergent matrix $g$ with $g\,Y(x^p)=Y\,g(0)$). Two theorems are proved about it: `units` (`Units.Main:8`): any two eigenvalues $a,b$ of the product of Frobenius matrices at a Teichmüller point $\alpha$ ($\alpha^{p^n}=\alpha$) satisfy $p^k a/b\in\overline{\mathbb Z}$ for some $k$; and `purity` (`TraceFormula.Main:7`): under any field isomorphism $j:\mathbb C_p\cong\mathbb C$ for which the traces of two conjugate systems are complex conjugate, $|j(a)|\le|j(b)|$ for eigenvalues at $\alpha$ and at $0$. The proof of `units` writes the entries of the solution matrix as "geometric series" produced by $p$-adic finite-state machines (`Diag.Machine`, `Diag.Automatic`, `Units.Defs`), using Dwork's $\pi$ with $\pi^{p-1}=-p$; the proof of `purity` is a Rankin-type argument with power sums of Frobenius traces (`TraceFormula.RankinPurity`, `TraceFormula.Dwork`, nuclear operators).
4. *Stepanov's method* (`StepanovMethod`). Unit roots and purity force the Frobenius of the reduction to have finite order $m$ for infinitely many $p$ (`Conjugates.algebraic`, `Frobenius.Main:14`), and `Sys.Irred.algebraic_of_torsion` (`StepanovMethod.Main:27`) turns torsion of the reductions into algebraicity of the fundamental matrix: an auxiliary polynomial in the trace of $Y(x)\,Y(x')^{-1}$ that vanishes to high order is constructed, and linear independence of the entries of an irreducible system over $K[x]$ gives a nonzero algebraic relation.

Side developments used on the way: the Chudnovsky criterion for abelian integrals (`AbelianIntegrals.Main`: an almost integral power series whose derivative is algebraic is algebraic), a Riemann–Hilbert construction of a Fuchsian system from a monodromy cocycle (`RiemannHilbert`), the converse direction and examples (`EquivalentForms.Converse`: algebraic solutions imply vanishing $p$-curvature; the hypergeometric example $n(1-x)y'=ky$ has vanishing $p$-curvature for $p\nmid n$, and $y'=y$ has nonvanishing $p$-curvature at every $p$).

**Main objects.**

| Lean object | Place | Definition | Classical comparison |
|---|---|---|---|
| `PCurvatureTheory.higher q A n` | `PCurvature.Statement.Curvature:8` | $H_0=1$, $H_{n+1}=q\,H_n'-n\,q'\,H_n+H_nA$ for $q\in R[x]$, $A\in M_r(R[x])$ | $H_n=q^n\cdot(\text{matrix of }\nabla_{d/dx}^n)$ for $\nabla=d/dx-A/q$ up to the sign convention; so $H_p$ is $q^p$ times the $p$-curvature matrix |
| `ZeroCurvature q A p` | `Statement.Curvature:13` | $p$ divides every coefficient of every entry of $H_p$ in $R$ | vanishing of the $p$-curvature modulo $p$; for $R=\mathcal O_K$ this is vanishing modulo every prime of $\mathcal O_K$ above $p$, so "for almost all $p$" is the classical "for almost all $\mathfrak p$" |
| `Sys R ι` | `PCurvature.Defs:17` | a pair $(q,A)$ with $q(0)$ a unit | a system $q\,y'=Ay$ regular at $0$ |
| `Sys.fund` | `Defs:31` | the solution matrix at $0$ with $Y(0)=1$, $Y=\sum_n \frac{1}{n!}\,q(0)^{-n}H_n(0)\,x^n$ | the fundamental matrix at a regular point |
| `Sys.Flat` | `Defs:37` | coefficients algebraic integers, and $M^pH_p\equiv0\bmod p$ for one $M$ and all $p$ | vanishing $p$-curvature for all $p$, with the finitely many bad primes absorbed into $M$ |
| `Sys.IsG` | `Defs:40` | entries of `fund` have denominators of size at most $C^n$ in degree $<n$ | Siegel's $G$-function condition (Galochkin's condition) |
| `Sys.Tame` | `Defs:50` | $q$ splits, and at every finite point and at $\infty$ there is a gauge transformation to $x\,dH/dx+H\,\mathrm{diag}(e)=BH$ with $e\in\mathbb Q^r$ | Fuchsian with rational local exponents |
| `Sys.AlgebraicMonodromy` | `Defs:61` | there are a number field $E\subset\mathbb C$ and $B:\mathbb C\to GL_r(\mathbb C)$ such that on every convex open set avoiding the poles, solutions $E$-rational in the frame $B$ at one point are $E$-rational at every point | monodromy conjugate into $GL_r(E)$ for a number field $E$ |
| `Sys.Algebraic` | `Defs:63` | every entry of `fund` is algebraic over $R[x]$ | all solutions algebraic |
| `Crystal T` | `PCurvature.Frobenius.Defs:30` | for a system over $\mathbb Z_p$: solution matrix $Y$ and an overconvergent invertible $g$ with $g\,Y(x^p)=Y\,g(0)$, and independence of the entries of $Y$ mod $p$ | Dwork's Frobenius structure on the reduction |
| `Units`, `Purity` | `Frobenius.Defs:47`, `:53` | the two eigenvalue statements described in stage 3 | new statements; together they say that the Frobenius eigenvalue ratios are units and pure, as for a unit-root crystal of weight $0$ |
| `Hull.TheoremK` | `PCurvature.Hull.Statement:97` | `PartOne ∧ PartTwo ∧ PartThree` for every Galois number field with a complex (non-real) embedding | new |
| `GrothendieckKatz.Connection`, `Model`, `PCurvaturesIn` | `GrothendieckKatz.Statement:15`, `:21`, `:39` | an integrable connection on an $A$-module; a model $B\subset A$ smooth over a finitely generated $\mathbb Z$-algebra $R\subset k$; $p$-curvatures congruent mod $p$ to elements of a set $\mathfrak h$ for $p\gg0$ | classical spreading-out of a connection and its $p$-curvatures $\psi_p(D)=\nabla_D^p-\nabla_{D^{[p]}}$ |
| `AlgebraicGroup L n`, `lieAlgebra` | `GrothendieckKatz.Statement:150`, `:160` | subgroup functor of $GL_n$ cut out by polynomials; $\{N: 1+N\varepsilon\in G(L[\varepsilon])\}$ | an algebraic subgroup of $GL_n$ and its Lie algebra |
| `Connection.IsGenericGaloisGroup` | `GrothendieckKatz.Statement:168` | $G$ is the stabilizer of all horizontal subspaces of all tensor constructions (`Construction`: unit, self, dual, sum, tensor) | the differential Galois group, defined Tannakianly (Katz) |

**Main theorems.**

- `PCurvatureTheory.grothendieck : Grothendieck` (`PCurvature.Main:6`; statement `PCurvature.Statement:10`). Let $K$ be a number field, $q\in\mathcal O_K[x]$, $q\neq0$, $A\in M_r(\mathcal O_K[x])$, and suppose $p\mid H_p$ for all primes $p\ge p_0$. Then for every field $L\supseteq K$, every $a\in L$ and every $y\in L[[t]]^r$ with
$$q(a+t)\,\frac{dy}{dt}=A(a+t)\,y,$$
every $y_i$ is algebraic over $L[t]$. This is Grothendieck's conjecture for the line minus the zeros of $q$, in the form "every formal solution at every point, regular or singular, is algebraic". Before this library it was known for Gauss–Manin connections (Katz, Publ. Math. IHÉS 39, 1970), for systems with solvable monodromy and rank one (D. V. and G. V. Chudnovsky, LNM 1135, 1985), and in further special cases (Bost, Publ. Math. IHÉS 93, 2001; André, 2004).
- `GrothendieckKatz.grothendieck : GrothendieckConjecture` (`GrothendieckKatz.Final:6`; statement `GrothendieckKatz.Statement:132`). For $k$ of characteristic $0$, $X$ smooth integral over $k$, $E$ locally free of finite type with an integrable connection $\nabla$: the $p$-curvatures vanish modulo $p$ for $p\gg0$ on some model of some nonempty affine open $\iff$ there is a finite étale surjective $\pi:Y\to X$ with $\pi^*(E,\nabla)\cong(\mathcal O_Y,d)^n$.
- `GrothendieckKatz.katz : KatzConjecture` (`Final:8`; statement `Statement:180`). For $L$ essentially of finite type over $k$ and a connection on an $L$-vector space, there is an algebraic group $G\subset GL_n$ that is the generic Galois group, whose Lie algebra contains the $p$-curvatures modulo $p$ for $p\gg0$, and $\mathrm{Lie}\,G\subseteq\mathrm{Lie}\,H$ for every algebraic $H$ with this property.
- Further forms proved in `GrothendieckKatz.Final` and `PCurvature.Main`: `onLine` (the line version over any field of characteristic $0$, with a finitely generated $\mathbb Z$-algebra in place of $\mathcal O_K$), `functionField` (for $L/k$ essentially of finite type, an integrable connection $\nabla=d+\sum_l F_l\,dg_l$ has $p$-curvatures $\equiv0$ iff it becomes trivial over a finite extension), `inCoordinates`, `fieldForm`, `reductionForm`, `scalarForm`; and `independenceOnVarieties`, `independenceOverFunctionFields` (the conditions do not depend on the model and the basis), `lieAlgebraIsSubspace`.
- Intermediate theorems: `algebraicMonodromy` (`PCurvature.Conditional:10`): $\mathrm{Flat}\wedge\mathrm{Irred}\Rightarrow\mathrm{AlgebraicMonodromy}$ over $\mathbb C$; `Units.grothendieck` (`Conditional:13`): `Units → Grothendieck`; `Monodromy.algebraic` (`Monodromy.Main:79`); `Zero.estimate` (`ZeroEstimate.Main:11`); `Hull.theoremK` (`Hull.Main:8`); `units` (`Units.Main:8`); `purity` (`TraceFormula.Main:7`); `Sys.Irred.algebraic_of_torsion` (`StepanovMethod.Main:27`); `AlmostIntegral.isAlgebraic` (`AbelianIntegrals.Main:62`).

**Uses and used by.** Imports from other folders only auxiliary results of `GaussianModel` (about 40 modules: Arakelov places and absolute values, Smith normal form, theta bounds, Mertens' estimate, a Cauchy–Pompeiu formula); nothing from `AutomorphicForms`, `Reciprocity`, or `ZilberPink`. It is imported only by `Results` (8 edges: `Results.Main` imports `PCurvature.Main`, `PCurvature.GrothendieckKatz.Final` and the statement modules).

**Results fed.** `p_curvature_theorem` (`Results/Main.lean:280`) is the conjunction of the eleven statements above and is proved by naming them. No other of the 29 theorems uses this folder.

---
## Folder `ZilberPink` (topic T026, 939 files, 172,627 lines)

### T026 `ZilberPink`: Zilber–Pink for Siegel modular varieties and $Y(1)^n$, effective Ackermann bounds, Pfaffian Khovanskii–Pila–Wilkie counting, and Ax–Schanuel

**What it builds.** Unconditional and effective unlikely-intersection theorems on Siegel upper half-spaces $\mathfrak{H}_g$ and products of modular curves, together with Pfaffian point-counting engines and conditional reduction frameworks for tori, powers of Legendre elliptic curves, universal Jacobi families, and general real-adjoint Shimura domains (939 files, 172,627 lines, 13,410 declarations across 16 subfolders). Its four principal engines are:

1. *Unconditional and effective Zilber–Pink for Siegel modular varieties* (`Siegel`, 64,269 lines; `SiegelEffective`, 22,980 lines; `MumfordTateComplexity`, 7,411 lines). Rather than invoking an algebraic quotient scheme $A_g$ or general o-minimal structures, subvarieties of $\Gamma \backslash \mathfrak{H}_g$ for a congruence subgroup $\Gamma \le \mathrm{Sp}_{2g}(\mathbb{Z})$ are modeled directly on $\mathfrak{H}_g$ as irreducible zero loci of Siegel modular forms (`SiegelZilberPink.Closed`, `Subvariety`), embedded projectively via level-$M$ theta-null constants (`thetaNull₂`, importing theta-ring and effective Faltings-height theorems from `AbcConjecture.NumberFields.ThetaHeights`). Functional transcendence (`Siegel.AxSchanuel`) establishes Ax–Schanuel along analytic arcs on $\mathfrak{H}_g$ using Maurer–Cartan logarithmic derivatives, Nash frames, monodromy Lie algebras, and subharmonic Gram-determinant growth; auxiliary-function determinant bounds (`Siegel.AuxiliaryFunction`, `Siegel.PointCounting`) give rational/algebraic point counts on reduced Siegel domains without general o-minimality; and `MumfordTateComplexity` + `Siegel.HeightBound` bound Galois orbits from below against the integer matrix complexity of the defining $\mathbb{Q}$-Lie subalgebra $\mathfrak{h} \subseteq \mathfrak{gl}_{2g}(\mathbb{Q})$ via period matrices and trace divisibility. `Siegel.Assembly.Main` closes `SiegelZilberPink.ZilberPink` unconditionally (discharging an empty `Prop` structure `Open` at line 166), and `SiegelEffective.Assembly.{EffectiveBound,UniformBound}` upgrades it to explicit Ackermann/power-tower bounds on the cardinality, theta-null defining degree, and Mumford–Tate complexity of optimal subvarieties.
2. *Unconditional Khovanskii Pfaffian zero bounds and Habegger–Pila rational-point counting* (`Khovanskii`, 2,053 lines). Proves an explicit $2^{2^{2^S}}$ upper bound on isolated nondegenerate zeros of Pfaffian chains of format $\le S$ on $\mathbb{R}^\iota$ and an explicit $2$-tower $O_S(T^{1/S})$ rational-point bound off algebraic arcs (`KhovanskiiBound.Final.khovanskii_bound_and_counts`).
3. *Modular and mixed modular-torus Zilber–Pink* (`Modular`, 29,654 lines; `ModularCurves`, 21,126 lines; `ModularCurvesEffective`, 6,795 lines; `ModularEffective`, 6,624 lines). Proves unconditionally: (a) differential Ax–Schanuel for the $j$-invariant via Ramanujan's $(P,Q,R)$ Eisenstein differential equations (`axSchanuelModularJ_holds`), (b) Weierstrass division towers for weighted convergent power series and mixed modular-torus Pila–Wilkie counting (`towerConstruction_holds`, `modular_torus_point_count`), and (c) explicit exponential-tower bounds $\le \delta^{2^{2^{2^{n+8}}}}$ for weakly optimal (geodesic-defect) subvarieties (`GEOn_holds`). Conditionally on an explicit polynomial-$abc$ inequality `IsogenyEstimate.AbcPoly A B` over number fields (paired with cyclic-isogeny bounds from `AbelianVarieties.IsogenyEstimate`), it proves Zilber–Pink for curves in $Y(1)^n$ (`zilberPinkModularCurves_holds`), modular-modular finiteness on curves in $Y(1)^n \times \mathbb{G}_m^k$ (`modular_torus_main_holds`), and effective exponential-tower bounds for optimal subvarieties of $\mathbb{A}^n_j$ (`OPTn_holds`).
4. *Shimura, universal-family, toric, and elliptic-power frameworks* (`Shimura`, 4,657 lines; `ShimuraEffective`, 1,499 lines; `UniversalFamily`, 1,690 lines; `UniversalFamilyEffective`, 346 lines; `ModularTori`, 1,305 lines; `EllipticPowers`, 1,057 lines; `Tori`, 991 lines; `AbelianType`, 170 lines). Formulates Zilber–Pink and effective Ackermann bounds for general $\mathbb{Z}$-Lie-lattice Hermitian domains (`ShimuraZilberPink.ZilberPink`, `ShimuraEffective.Effective`, `IsobaricSumTheory.ZilberPink`), universal Kuga/Jacobi-Laurent families (`ZilberPinkUniv`, `ZilberPinkMixed`), multiplicative tori $\mathbb{G}_m^n$ (conditional on a relative $S$-unit height inequality `TermsRel`), $Y(1)^a \times \mathbb{G}_m^n$, and powers $E_\lambda^n$ of Legendre elliptic curves (conditional on `LegendreCurveHypothesis`), proving bounded-denominator compact finiteness (`Shimura.Finiteness.Main`), CM-enlargement descent definitions (`Shimura.Assembly.Descent`), and master implication assemblies (`zilberPink_tori_of_implications`, `zilberPink_ellipticPowers_of_leaves`); these subpackages do not close unconditional top-level theorems inside `ZilberPink` itself.

**Main objects.**

- `SiegelZilberPink.siegel g`, `IsForm Γ k f`, `Subvariety 𝓕 W`, `dim 𝓕 W` (`ZilberPink.Siegel.Statement:14`, `:22`, `:36`, `:43`): $\mathfrak{H}_g = \{\tau \in M_g(\mathbb{C}) : \tau^T = \tau,\ \operatorname{Im}(\tau) > 0\}$, holomorphic weight-$k$ Siegel modular forms for $\Gamma \le \mathrm{Sp}_{2g}(\mathbb{Z})$ with cusp growth bounds on $\operatorname{Im}(\tau) \ge c I_g$, irreducible non-empty zero sets of modular forms on $\mathfrak{H}_g$, and dimension defined by supremum of strict chains of `Subvariety`. *Variant:* avoids scheme-theoretic Baily–Borel compactification by defining subvarieties and Krull dimension directly through zero loci of global Siegel modular forms on $\mathfrak{H}_g$ (justified by `Sound`, `ZilberPink.Siegel.Statement:73`, which proves `dim (siegel g) = g(g+1)/2` and existence of a least special closure).
- `SiegelZilberPink.domain 𝔥`, `Special Γ S`, `defect 𝓕 Γ W`, `Optimal 𝓕 Γ V W`, `Atypical 𝓕 Γ S V W` (`ZilberPink.Siegel.Statement:50`–`:65`): for a $\mathbb{Q}$-Lie subalgebra $\mathfrak{h} \subseteq \mathfrak{gl}_{2g}(\mathbb{Q})$, `domain 𝔥` is $\{\tau \in \mathfrak{H}_g : \exists J \in \mathfrak{h}_{\mathbb{R}},\ J \binom{\tau}{I_g} = i \binom{\tau}{I_g}\}$, and `Special Γ S` is the $\Gamma$-orbit of a non-empty `domain 𝔥`. Note on definition vs. classical name: because $\mathfrak{h}$ is any $\mathbb{Q}$-Lie subalgebra of $\mathfrak{gl}_{2g}(\mathbb{Q})$ whose real span contains a complex structure $J$ (not restricted to the Lie algebra of a Mumford–Tate $\mathbb{Q}$-group), check carefully in downstream uses that `domain 𝔥` includes weakly special / Hodge-type loci defined by Lie subalgebras, while `Sound` proves every `Special Γ S` is a `Subvariety` and every `W` has a least special container $S(W)$, with $\operatorname{defect}(W) = \dim S(W) - \dim W$, `Optimal` ($W \subsetneq W' \subseteq V \implies \operatorname{defect}(W) < \operatorname{defect}(W')$), and `Atypical` ($\dim V + \dim T < \dim W + \dim S$).
- `SiegelEffective.Effective`, `SiegelTowerBound`, `lev`, `kap` (`ZilberPink.SiegelEffective.Statement:47`–`:51`): explicit Ackermann level $M_0(g) = (A_5(g+99))!$, exponent $\kappa(M) = A_5(M+999)$, and base-$2$ tower `SiegelTowerBound g M δ e` of height $16g^4 + 40$ bounding the number of optimal subvarieties of $V$ ($\le C(\delta,e) D^{1/e}$), their theta-null projection degrees, and the $\mathbb{Z}$-matrix generator size ($\le (C(\delta,1) D)^{\kappa(M)}$) of their special closures when $V$ is cut out in degree $\delta$ at level $M$ ($M_0(g) \mid M$) over an extension of transcendence basis of relative degree $\le D$. *New* (effective Ackermann/tower realization of Zilber–Pink on $\mathfrak{H}_g$).
- `ShimuraZilberPink.LieLat n`, `pts L`, `dom L J₀`, `IsForm` (`ZilberPink.Shimura.Statement:7`–`:46`): a rank-$n$ integral Lie lattice with structure matrices $c_i \in M_n(\mathbb{Z})$, the Hermitian symmetric locus $\{J \in \mathbb{R}^n : (\operatorname{ad} J)^3 = -\operatorname{ad} J,\ -B(1 + 2(\operatorname{ad} J)^2) > 0\}$ where $B_{ij} = \operatorname{tr}(c_i c_j)$ is the Killing form, its connected component `dom L J₀`, and automorphic forms on holomorphic $(+i)$-eigenframes. *Variant:* represents adjoint real Hermitian symmetric domains concretely by integral Lie lattices and $\operatorname{ad}(J)$-complex structures rather than Deligne Shimura data $(G,X)$ over $\mathbb{Q}$.
- `KhovanskiiBound.Chain α L`, `HasFormatAtMost S L` (`ZilberPink.Khovanskii.Statement:22`–`:26`): smooth Pfaffian chain $L = (\varphi_1,\dots,\varphi_r)$ on $\mathbb{R}^\iota$ with $\partial_j \varphi_m \in \operatorname{span}_{\mathbb{R}}(\{1, x_i\} \cup \{\varphi_1,\dots,\varphi_m\})^\alpha$ and $|\iota| + r \le S$, $S \ge 16$. *Same* as Khovanskii's classical Pfaffian chain format.
- `ZilberPinkModularCurves.ModRel N x y`, `IsCMValue x`, `ZilberPinkModular.defect q` (`ZilberPink.ModularCurves.Statement:17`–`:21`, `ZilberPink.Modular.Statement:17`): $x = j(\tau)$ and $y = j(N\tau)$ for $\tau \in \mathfrak{H}$ (classical modular polynomial relation $\Phi_N(x,y)=0$ when $N \ge 1$), CM $j$-values at imaginary quadratic $\tau$, and Habegger–Pila modular defect of a prime ideal $\mathfrak{q} \subset \mathbb{C}[X_1,\dots,X_n]$. *Same* as classical modular unlikely-intersection definitions.
- `IsogenyEstimate.AbcPoly A B` (`AbelianVarieties.IsogenyEstimate.Statement:25`): uniform polynomial-in-degree $abc$ bound $h(t) \le A [F:\mathbb{Q}]^B (1 + \operatorname{rad}_{abc}(t) + \frac{1}{[F:\mathbb{Q}]}\log |\Delta_F|)$ for all number fields $F$ and $t \in F \setminus \{0,1\}$ (imported from `AbelianVarieties`, used as an explicit hypothesis across the modular Zilber–Pink theorems).

**Main theorems.**

- `SiegelZilberPinkAssembly.zilberPink : SiegelZilberPink.ZilberPink` (`ZilberPink.Siegel.Assembly.Main:815`; statement `ZilberPink.Siegel.Statement:83`): unconditionally, for every $g \in \mathbb{N}$ and every congruence subgroup $\Gamma \le \mathrm{Sp}_{2g}(\mathbb{Z})$, the modular-form subvariety model on $\mathfrak{H}_g$ satisfies $\operatorname{Sound}(\operatorname{forms}\Gamma, \Gamma)$ (points and special loci are subvarieties, $\dim \mathfrak{H}_g = g(g+1)/2$, least special closures exist), every subvariety $V \subseteq \mathfrak{H}_g$ has only finitely many optimal subvarieties $\{W : \operatorname{Optimal}(V,W)\}$, and for every special $S$ and subvariety $V \subseteq S$ there is a finite set $\mathcal{Q}$ of atypical subvarieties containing every atypical component of $V$ in $S$.
- `SiegelEffective.EffectiveBoundCorollaries.effective : SiegelEffective.Effective` (`ZilberPink.SiegelEffective.Assembly.EffectiveBound:9`; statement `ZilberPink.SiegelEffective.Statement:51`) and `effectiveU : EffectiveUniformOptimalBound` (`ZilberPink.SiegelEffective.Assembly.UniformBound:28`): unconditionally, for every $g \in \mathbb{N}$, every level $M > 0$ divisible by $(A_5(g+99))!$, every congruence subgroup $\Gamma \supseteq \Gamma(M)$, every field $K \subset \mathbb{C}$ of relative degree $\le D$ over a purely transcendental extension of $\mathbb{Q}$, every $e > 0$, and every closed set $V \subseteq \mathfrak{H}_g$ cut out over $K$ by level-$M$ theta-null forms of degree $\le \delta$, the number of optimal subvarieties of $V$ and their stabilized theta-null degrees over $K$ are at most $C_{g,M}(\delta,e)\, D^{1/e}$, and the least special container of each optimal subvariety is generated by integer matrices of entry size at most $(C_{g,M}(\delta,1)\, D)^{\kappa(M)}$, where $C_{g,M}(\delta,e) = \operatorname{tw}_2(16g^4+40, \delta + e + A_5(M+999))$.
- `KhovanskiiBound.Final.khovanskii_bound_and_counts` (`ZilberPink.Khovanskii.Main:36`; statements `ZilberPink.Khovanskii.Statement:35`–`:46`): unconditionally, (1) any finite set $P \subset \mathbb{R}^\iota$ of zeros with invertible Jacobian of a system $H_i \in W(L)^S$ over a Pfaffian chain $L$ of format $\le S$ satisfies $|P| \le 2^{2^{2^S}}$; and (2) for any $g \in W(L)^S$, coordinate subset $\Lambda \subseteq \iota$, and $T \ge 1$, any finite set $P$ of zeros of $g$ that are isolated from all nonzero bivariate real polynomial relations on $\Lambda$ and have integer $\Lambda$-coordinates bounded by $T$ satisfies $|P| \le \operatorname{tw}_2(|\Lambda|+12, S)\, T^{1/S}$.
- `ZilberPinkModular.Final.axSchanuelModularJ_holds : ZilberPinkModular.AxSchanuelModularJ` (`ZilberPink.Modular.MainTheorems.AxSchanuel:14`; statement `ZilberPink.Modular.Statement:88`): unconditionally, for an algebraically closed constant field $C$ of characteristic $0$, a differential field $(F,D)$ with $\ker D = C$, and tuples $t, P, Q, R : \iota \to F$ ($\iota$ finite non-empty) with $D(t_i) \neq 0$, $Q_i^3 \neq R_i^2$, and Ramanujan's differential relations $D(P_i) = D(t_i)(P_i^2 - Q_i)$, $D(Q_i) = 4 D(t_i)(P_i Q_i - R_i)$, $D(R_i) = 6 D(t_i)(P_i R_i - Q_i^2)$, defining $j_i = 1728 Q_i^3 / (Q_i^3 - R_i^2)$, either
$$|\iota| + 1 \le \operatorname{tr.deg}_C C(t_i)_{i \in \iota} + \operatorname{tr.deg}_C C(j_i)_{i \in \iota}$$
or there exist $i \neq k$ with $\operatorname{tr.deg}_C C(t_i, t_k) \le 1$ and $\operatorname{tr.deg}_C C(j_i, j_k) \le 1$.
- `ZilberPinkModularCurves.Top.zilberPinkModularCurves_holds : ZilberPinkModularCurves.ZilberPinkModularCurves₂` (`ZilberPink.ModularCurves.Main:11`; statement `ZilberPink.ModularCurves.Statement:39`): assuming `IsogenyEstimate.AbcPoly A B` ($A \ge 1$), for every algebraically closed $K \subseteq \mathbb{C}$, $n \in \mathbb{N}$, and prime ideal $\mathfrak{p} \subset K[X_1,\dots,X_n]$ of Krull dimension $1$ that is `NotSpecial` (no coordinate constantly CM, no distinct pair constantly satisfying $\Phi_N = 0$), the set of points $x \in V_{\mathbb{C}}(\mathfrak{p})$ satisfying two distinct special pair conditions (`IsSpecialPair x i k` and `IsSpecialPair x i' k'`) is finite.
- `ModularEffective.Final.GEOn_holds : WeaklyOptimalDegreeBound` and `OPTn_holds : OptimalSubvarietyBoundOfAbc` (`ZilberPink.ModularEffective.Assembly.Main:11`, `:13`; statements `ZilberPink.ModularEffective.Statement:33`, `:47`): unconditionally, every geodesic-defect optimal prime $\mathfrak{q} \supseteq \mathfrak{p}$ over an ideal $\mathfrak{p} \subset \mathbb{C}[X_1,\dots,X_n]$ generated in degree $\delta \ge 2$ has stabilized eliminating degree and constant modular-relation levels $\le \delta^{2^{2^{2^{n+8}}}}$; and assuming `IsogenyEstimate.AbcPoly A B`, the number, degree, CM discriminants, and modular levels of all defect-optimal primes $\mathfrak{q} \supseteq \mathfrak{p}$ over a field $K_0$ of degree $\le D$ over $\mathbb{Q}(t_1,\dots,t_r)$ are bounded by $\operatorname{tw}_2((n+3)(4n+40), n + \delta + A + B + D + 2^{16})$.

**Uses and used by.** Outgoing imports outside Mathlib (546 Mathlib edges): `T005 AbelianVarieties` (85 edges, all into `AbelianVarieties.IsogenyEstimate.*` for cyclic-isogeny and Vélu height estimates) and `T002 AbcConjecture.NumberFields` (22 edges, all into `AbcConjecture.NumberFields.ThetaHeights.*` for theta-null projectivity, Jacobi reduction, and effective Faltings-height Jacobian bounds). Incoming imports: `T005 AbelianVarieties` (75 edges, notably `AbelianVarieties.UniformBounds.{Main,RelativeMain}` and `AndrePinkZannier.*`, which use `SiegelZilberPinkAssembly.zilberPink`, `SiegelEffective.fx`, and `MumfordTateComplexityBound` to prove uniform André–Pink–Zannier, isogeny, and Zarhin-trick bounds), `T040 AnabelianGeometry.TeichmullerForms` (13 edges into `ZilberPink.Siegel.{WeaklySpecial,ProjectiveModels,ThetaHeightComparison,GaloisAction}` for Hecke orbits and Siegel Galois markings), and `T025 Motives` (9 edges into `MumfordTateComplexity.PeriodTheorem` and `Siegel.{GaloisAction,WeaklySpecial,ThetaHeightComparison}` for Faltings' period theorem and canonical height lifts).

**Results fed.** Named directly in `Results` proofs: none. Reached heavily in the declaration dependency graph (and module import closure) of two `Results` theorems: `section_conjecture_theorem` (5,209 theorems/lemmas of `T026` reached, all 939 modules in import closure, via `AnabelianGeometry.TeichmullerForms` and `AbelianVarieties.UniformBounds`) and `weights_zero_one_iff_abelian_varieties` (466 theorems/lemmas of `T026` reached, 78 modules in import closure, via `Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.faltings`, hence also feeding the alias `riemannForMotives` / `automorphyOfMotives` only if they included `weights_zero_one_iff_abelian_varieties`, which they do not). Note that `ZilberPink` is *not* one of the 29 standalone `Results.*` challenge theorems, even though `SiegelZilberPink.ZilberPink` and `SiegelEffective.Effective` are proved unconditionally here.

---
## Folder `Reciprocity` (34 topics, 3,477+ files, 1,680,255 lines)

The `Reciprocity` folder (34 topics, 1,680,255 lines) carries the global Langlands reciprocity engine in both directions between automorphic representations of $\mathrm{GL}_n(\mathbb{A}_F)$ and $\ell$-adic / Langlands-group representations over number fields, together with Fontaine–Mazur algebraicity/automorphy, weight-monodromy, $p$-adic de Rham comparison, and Hasse–Weil $L$-functions. It divides into four layers:

1. `Reciprocity.RegularWeight` (31 topics, 1,312,175 lines, anchored by `T279 Statements` and `T225 Assembly`): global reciprocity (`RegularReciprocity.Top.reciprocityC : ReciprocityCompatibleEverywhere`) in both directions between regular algebraic cusp forms on $\mathrm{GL}_n(\mathbb{A}_F)$ over totally real or CM number fields $F$ and irreducible $p$-adic Galois representations (`Kind.pcr`, `.pst`, `.dR`) with distinct Hodge–Tate weights, without any self-duality / polarization restriction (`FontaineMazurIrreducible`), proved via Taylor–Wiles–Kisin–Calegari–Geraghty derived patching with change of weight (`ChangeOfWeight`, `WeightedShifting`), PEL/Iwahori Shimura varieties, and parahoric/semistable local-global compatibility at $p$ and away from $p$.
2. `Reciprocity.FontaineMazur` (`T010`, 310,760 lines): proves unconditionally over $\mathbb{Q}$ and general number fields that weight-zero geometric representations with finite local inertia image at $\ell$ have finite global image (`weightZeroImpliesFiniteImage`), that irreducible finitely ramified de Rham representations are arithmetic/pure (`geometricRepresentationsAreArithmetic`), that pure $\ell$-adic representations satisfy weight-monodromy at all $\mathfrak{q} \nmid \ell$ (`weightMonodromyForPureRepresentations`), are automorphic and tempered (`automorphic`, `haveTheirForms`), and have entire/meromorphic completed Hasse–Weil $L$-functions with true local factors at ramified primes satisfying the functional equation and the Riemann hypothesis (`hasseWeilTrue`).
3. `Reciprocity.AllWeights` (`T094`, 47,091 lines): removes the regular-weight and totally-real/CM restrictions to establish `AutomorphicToGalois` for arbitrary algebraic forms (`existence_given`), Faltings' $p$-adic de Rham comparison and Deligne/Jannsen weight-monodromy for smooth projective varieties (`faltingsDeRham`, `Closing.whole`, `WeightMonodromyCohomology.whole`), global weight-monodromy at all places including $v \mid \ell$ (`ReciprocityAllWeights.MainTheorems₅.galois`), Fontaine local-global compatibility at $\ell$ (`MainTheorems₅.rings`), and all-field functorial transfers (`everyEnd`).
4. `Reciprocity.LocalLanglands` (`T277`, 10,229 lines): packages the local-global dictionary (`LocalLanglandsTheory.localGlobal`, `ofInterface`, `ofClaimAt`) linking an abstract global Langlands group `Datum` (an extension of $\operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ receiving local Weil–$\mathrm{SU}_2$ embeddings at all primes and $\mathbb{C}^\times$, $j$ at $\infty$) to unitary isobaric automorphic representations, local $\varepsilon$- and $L$-factors, functoriality for all continuous $L$-homomorphisms, strong Artin, Ramanujan, and the Grand Riemann Hypothesis.

---

### T277 `Reciprocity.LocalLanglands` (117 files, 10,229 lines, 1,016 declarations)

**What it builds.** Constructs the local-global Langlands-group interface and proves that any global Langlands group `Datum` satisfying the eight axioms `Datum.Laws` yields full local-global compatibility at every finite, real, and complex place, bijective correspondence between unitary representations of the Langlands group and unitary isobaric automorphic representations of $\mathrm{GL}_n(\mathbb{A}_k)$, and nine global `Consequences` (`Ramanujan`, `Locality`, `Functoriality`, `BaseChange`, `Induction`, `StrongArtin`, `ArtinType`, `RootNumber`, `GrandRiemann`). Its subfolders handle $\operatorname{Aut}(\mathbb{C})$-conjugation of local parameters, Bernstein–Zelevinsky classification, and Rankin–Selberg pairs (`Conjugates`, 1,697 lines), local Godement–Jacquet zeta germs and Rankin–Selberg Euler products (`GodementJacquet`, 1,320 lines), unramified/ramified Euler factors and archimedean parameters (`EulerFactors`, 911 lines; `Archimedean`, 908 lines), Deligne constants, conductors, and self-dual Haar measures (`LocalFactors`, 695 lines), Deligne–Serre functional equations (`FunctionalEquations`, 605 lines), and the global Langlands-group axioms and consequences (`Compatibility`, 634 lines; `Consequences`, 712 lines; `WeilGroups`, 642 lines; `Induction`, 554 lines).

**Main objects.**

- `LocalLanglandsTheory.Datum`, `Datum.Laws`, `Datum.IsLanglands`, `LanglandsGroup` (`Reciprocity.LocalLanglands.Compatibility.Interface:17`–`:92`): a topological group $Z$ with a surjective homomorphism $\operatorname{gal} : Z \to \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ (with open point stabilizers), chosen maximal ideals $P(p) \subset \mathcal{O}_{\overline{\mathbb{Q}}}$ above each prime $p$, local Weil-group lifts $w_p$ and commuting $\mathrm{SU}_2(\mathbb{C}) \to Z$ homomorphisms $s_p$, and archimedean Weil data $(\iota : \mathbb{C}^\times \to Z,\ j \in Z,\ j^2 = \iota(-1),\ j \iota(u) = \iota(\bar{u}) j)$. `Datum.Laws` requires bijective attachment up to Satake parameters a.e. between unitary representations $\rho : H_K \to U_n(\mathbb{C})$ (where $H_K = \operatorname{gal}^{-1}(\operatorname{Gal}(\overline{\mathbb{Q}}/K))$) and unitary real-isobaric sums on $\mathrm{GL}_n(\mathbb{A}_K)$, infinitesimal-character trace matching on $\iota(\mathbb{C}^\times)$, completed $L$-functions satisfying $\Lambda(s) = 0 \implies \operatorname{Re}(s) = 1/2$, Artin finiteness when $Y$ is cuspidal of infinitesimal character $0$, and separating rank-$1$ Hecke characters. *New* (concrete axiomatization of Langlands' hypothetical global group $\mathcal{L}_K$ via an absolute group $Z$ over $\mathbb{Q}$ with embedded local Weil–$\mathrm{SU}_2$ data).
- `LocalLanglandsTheory.Compatible A D ρ`, `Correspondence D`, `LGroup k E n`, `Functoriality`, `Consequences` (`Reciprocity.LocalLanglands.Compatibility.Statement:41`–`:107`): `Compatible A D ρ` upgrades a.e. Satake matching (`IsAttachedParameter`) to `TemperedFin A`, `TemperedInf A`, and exact trace equality between $\rho$ on every local Weil–$\mathrm{SU}_2$ / $\mathbb{C}^\times$ / real-Weil element and the local Langlands parameter characters (`finiteParameterCharacter`, `characterOnComplexUnits`, `characterOnNontrivialCoset`) of the isobaric sum $A$. `LGroup k E n` defines the semidirect product $\bigl(\prod_{i=1}^s U_{n_i}(\mathbb{C})^{\operatorname{Emb}_k(E_i)}\bigr) \rtimes \operatorname{Gal}(\overline{\mathbb{Q}}/k)$ for Weil-restricted unitary dual groups, and `Functoriality` asserts functorial transfer along every continuous homomorphism into $U_m(\mathbb{C})$. *Same* as classical Langlands functoriality for Weil restrictions of $\mathrm{GL}_{n_i}$, formulated via the compact unitary form $U_{n_i}(\mathbb{C})$ (which suffices for unitary representations).

**Main theorems.**

- `LocalLanglandsTheory.localGlobal : LocalLanglandsTheory.LocalGlobal` (`Reciprocity.LocalLanglands.Compatibility.LocalGlobal:4`) and `ofInterface` (`:5`): unconditionally proves `IsRecs rec'` (the local Langlands correspondence package) and that for every global Langlands datum $D$ satisfying `D.IsLanglands`, full local-global `Compatibility D`, bijective `Correspondence D` (with irreducibility $\iff$ cuspidality `A.card = 1`), and all nine global `Consequences` hold over every number field $k$.
- `LocalLanglandsTheory.ofClaimAt` (`Reciprocity.LocalLanglands.Compatibility.EveryGroup:4`): transports any model-independent Langlands-group witness $(C, \Omega, Z, N)$ (over abstract rings $(C,\Omega)$ characterized as $\mathbb{C}$ with $\pi,\Gamma$ and $\overline{\mathbb{Q}}$) via ring isomorphisms $\Psi : C \simeq \mathbb{C}$, $\Theta : \Omega \simeq \overline{\mathbb{Q}}$ into a concrete `LocalLanglandsTheory.Datum` satisfying `Compatibility` and `Correspondence`.
- `LocalLanglandsTheory.LocalFactorsConductors.result_of` (`Reciprocity.LocalLanglands.LocalFactors.Main:11`): deduces agreement of local $L$-factors, $\varepsilon$-factors, conductors, and Deligne–Langlands constants from transfers and local zeta-integral axioms.
- `pairs` (`Reciprocity.LocalLanglands.Conjugates.RankinSelbergPairs:137`): local Rankin–Selberg pair factor theorem referenced across 838 external declarations (including `Results/Main.lean:138` in `riemann_hypothesis_standard_and_pairs`).

**Uses and used by.** Imports `T038 Functoriality.SmallRank.PadicGroups` (22 edges), `T020 AutomorphicForms.GeneralLinear.NumberFields` (18), `T001 Functoriality.SmallRank.AutomorphicForms` (12), `T019 Functoriality.SmallRank.LFunctions` (11), `T104 Functoriality.SmallRank.Statements` (8), `T116 Functoriality.SmallRank.Adeles` (8), `T094 Reciprocity.AllWeights` (7), and `T021 Results` (7). Imported by `T021 Results` (90 edges), `T006 GaussianModel.RankTwo` (21), `T094 Reciprocity.AllWeights` (4), `T020` (2), and `T508 BridgeLanglandsGroup` (1).

**Results fed.** In the import closure of 20+ of the 29 `Results.*` theorems (117/117 modules in `words`, 116 in `galois_to_automorphic` and `automorphic_to_galois`, 89 in `functoriality_all_representations`, `cusp_forms_equiv_irreducible_representations`, `riemann_hypothesis_automorphic_and_sato_tate`, `purity_and_riemann_hypothesis`, etc.); above-baseline theorem reach peaks in `automorphic_to_galois` (705 theorems reached) and `functoriality_all_representations` / `riemann_hypothesis_automorphic_and_sato_tate` / `hasse_weil_smooth_proper` (587 vs. 576 baseline), and `LocalLanglandsTheory.Datum` / `LGroup` / `IsArtin` directly supply the vocabulary of `Results/Main.lean` (`functoriality_all_representations`, `cusp_forms_equiv_irreducible_representations`, `eigenvalue_one_quarter_implies_artin`, `artin_type_implies_artin`).

---

### T279 `Reciprocity.RegularWeight.Statements` (54 files, 10,007 lines, 1,145 declarations)

**What it builds.** Defines the statement layer and shared homological/patching interfaces for the 31-topic `Reciprocity.RegularWeight` sub-library. It divides into seven subpackages: `WeightChange` (4,407 lines: finite and profinite coefficient modules, $\Delta$-functors, Euler-characteristic lengths, patched functors, and local Iwahori monoid data at $p$ for change-of-weight patching), `LocalGlobalCompatibility` (2,794 lines: `WeightedShifting` parametric degree-shifting statements, Hecke rings away from $S$, Siegel–Satake polynomials, and Taylor–Wiles primes), `EndStatements` (1,740 lines: global $p$-adic Galois representations of kinds `.pcr`, `.pst`, `.dR`, regular Hodge–Tate weights, polarized and unpolarized Fontaine–Mazur and automorphic-to-Galois reciprocity statements `Reciprocity` and `ReciprocityCompatibleEverywhere`), `ArithmeticCohomology` (471 lines: `IntegralDuality` annihilation predicates), `ChangeOfWeight` (439 lines), `Reciprocity` (103 lines: `RegularReciprocityRestated`, an independent cleaner restatement `L4`, `L3`, `Bij`, `All` of regular-weight reciprocity), and `MiddleDegreeVanishing` (53 lines).

**Main objects.**

- `RegularReciprocity.St.SemistablePeriodRing p`, `σS`, `IsSemistableRep`, `Kind` (`Reciprocity.RegularWeight.Statements.EndStatements.GlobalReciprocity:12`–`:29`): constructs $B_{\mathrm{st}}$ directly as the polynomial ring `Polynomial (Bcris p)` $= B_{\mathrm{cris}}[X]$ where $g \in G_{\mathbb{Q}_p}$ acts on $B_{\mathrm{cris}}$ by $\sigma_B(g)$ and sends $X \mapsto X + \log([\tilde{p}^g / \tilde{p}])$ (`logTeichmuller (kummerCocycleTilt g)`), with monodromy $N = -d/dX$ implicit in the polynomial structure; `Kind` indexes `.pcr` (potentially crystalline), `.pst` (potentially semistable), and `.dR` (de Rham). *Same* mathematical ring $B_{\mathrm{st}} = B_{\mathrm{cris}}[\log[\varpi^\flat]]$, realized concretely as $B_{\mathrm{cris}}[X]$ with Kummer-cocycle Galois twist.
- `RegularReciprocity.St.RegGeom k F μ ρ`, `Pol F ρ`, `PolAny F ρ`, `Aut F ι μ ρ`, `AutLev F ι μ ρ` (`GlobalReciprocity:51`–`:90`): for a prime $p$, $n \ge 1$, a number field $F \subset \overline{\mathbb{Q}}$, and $\rho : G_{\mathbb{Q}} \to \mathrm{GL}_n(\overline{\mathbb{Q}}_p)$ (restricted to $G_F$), `RegGeom k F μ ρ` requires continuity/homomorphism on $G_F$, unramifiedness outside a finite set of rational primes, local condition `LocAt k F P ρ` above $p$, and local de Rham admissibility with *distinct* (`Nodup`) cardinality-$n$ integer Hodge–Tate weight multisets $\mu(j)$ for every $j : \overline{\mathbb{Q}} \hookrightarrow \overline{\mathbb{Q}}_p$. Notice that `Pol` requires a *symmetric* polarization matrix $X^T = X$ with $\rho(g)^T X \rho(c g c) = \chi(g) X$ for every complex conjugation $c$, whereas `PolAny` omits $X^T = X$ (allowing symplectic/skew-symmetric signs), and `OddAuto`/`OddCases` proves `PolAny → Pol` (automatic oddness/sign of the multiplier!). `Aut F ι μ ρ` asserts existence of a cusp form $\varphi$ on $\mathrm{GL}_n(\mathbb{A}_F)$ and an integer shift $e \in \mathbb{Z}$ matching the infinitesimal character $(\frac{n-1-e}{2} - m)_{m \in \mu(j)}$ and Frobenius-Satake polynomials a.e. (`AutLev`: at *every* prime $\mathfrak{P} \nmid p$ where $\rho$ is unramified).
- `RegularReciprocity.St.Reciprocity`, `ReciprocityCompatibleEverywhere` (`EndStatements.Reciprocity:13`, `EndStatements.ReciprocityFullCompatibility:6`): the master conjunction of unpolarized `FontaineMazurIrreducible k` (every irreducible `RegGeom k` representation over a totally real or CM field is automorphic!), `ReciprocityBijection` for `.dR` and `.pst` and `PotCrystallineBijection`, `PureHodgeTateWeights`, `OddSign`, `CrystallineFrobeniusMatch`, `LocalGlobalFullAtP`, `LocalGlobalFull` away from $p$, and `PadicMonodromyTheorem`.
- `ChangeOfWeight.ProfiniteCoefficientModule`, `FiniteCoefficientModule`, `DeltaFunctor`, `PatchedFunctor` (`WeightChange.EulerLengths:50`–`:282`): homological patching functors on complexes over complete local $\mathcal{O}$-algebras whose Euler-characteristic lengths remain invariant under change of weight. *Variant* of Calegari–Geraghty / Pan–Thorne patched-complex formalism, tracking explicit Euler lengths on finite quotient modules.

**Main theorems.**

- `RegularReciprocity.World.Skel.key`, `Skel.bij` (`EndStatements.GaloisDefinitions:547`, `:563`) and `AlmostEverywhereDual.good`, `AlmostEverywherePowerSumMatching.exists_frob` (`:747`, `:1238`): skeleton bijections and power-sum / Chebotarev Frobenius matching lemmas reducing equality of Galois representations up to conjugation to a.e. trace/charpoly matching.
- `WeightedShifting.twK_holds`, `galOf_holds`, `dnA_holds`, `dnQ_holds` (`LocalGlobalCompatibility.HeckeRingsGaloisPoints:516`, `:629`; `ParametricShiftingStatements:293`, `:302`): base algebraic reductions for Taylor–Wiles Hecke-ring Galois points and parametric degree shifting.

**Uses and used by.** Imports `T033 Families` (29), `T015 GaloisRepresentations` (16), `T029 AutomorphicForms` (15), `T066 HomologicalAlgebra` (8), `T027 PadicHodgeTheory` (7), `T104 Functoriality.SmallRank.Statements` (6), `T001` (4), `T143` (4), `T043` (4). Imported by `T033` (121), `T015` (75), `T029` (47), `T043` (34), `T066` (30), `T225 Assembly` (22), `T143` (12), `T027` (9), `T098 ArtinConjecture.GaloisFields.Statements` (5).

**Results fed.** All 54 modules lie in the import closure of 20+ of the 29 `Results.*` theorems (244 theorems reached uniformly via `ArtinConjecture` and `Reciprocity.RegularWeight.Assembly`), providing the exact regular-weight reciprocity target `RegularReciprocity.St.ReciprocityCompatibleEverywhere` consumed by `ArtinConjecture` on the route to all reciprocity and $L$-function `Results`.

---

### T225 `Reciprocity.RegularWeight.Assembly` (49 files, 13,349 lines, 1,010 declarations)

**What it builds.** Assembles the proofs from all 29 subject subfolders of `Reciprocity.RegularWeight` to discharge `RegularReciprocity.St.Reciprocity` (`RegularReciprocity.Top.reciprocity`) and `RegularReciprocity.St.ReciprocityCompatibleEverywhere` (`RegularReciprocity.Top.reciprocityC`). It splits into `Assembly.Reciprocity` (9,396 lines: `WeightStatements`, `ChangeOfWeight`, `AutomorphyFromChangeOfWeight`, `Oddness`, `TotallyRealCharacters`, `GaloisRepresentations`, `IndependentFormulation`, `LocalGlobalAtP`, `LocalGlobalAwayFromP`, `Main`, `FullReciprocity`), `Assembly.RegularAlgebraic` (2,783 lines: irreducibility and purity of Galois representations attached to regular algebraic cusp forms), `Assembly.LocalGlobalCompatibility` (1,130 lines: semistable compatibility at all weights and annihilation of torsion/degree-shifted cohomology), and `Assembly.Cohomology` (40 lines: torsion-coefficient vanishing lifts).

**How the proof goes.** Visible directly in `ChangeOfWeight.lean` and `AutomorphyFromChangeOfWeight.lean`:
1. Start from Galois representations attached to polarized/unitary-Shimura forms and seed automorphy-lifting theorems (`pa0`, `galM_false`).
2. Assemble the patched change-of-weight functor (`changeOfWeight_of_weightChangeLevel : ChangeOfWeight.T.LiftingWithWeightChange` in `ChangeOfWeight:35`, proved unconditionally as `ReciprocityAssembly.weight` in `WeightStatements:1812`) using Taylor–Wiles product levels (`T043`), integral localization and ultraproduct patching (`T033`, `T143`), integral Poincaré/Borel–Serre duality (`IntegralDuality.topC_holds`, `T066`), and $\mathrm{GL}_n$-cohomology (`AutomorphicCohomology.a2o_holds`, `T029`).
3. Deduce potential automorphy with change of weight for *unpolarized* potentially crystalline representations (`pa1 : W0.PotentialAutomorphyAll .pcr`, `AutomorphyFromChangeOfWeight:20`), using non-polarized base change, crystalline-box deformation density (`FramedDeformation.CrystallineBox.algBox`), Frattini field-avoidance (`frattini_avoidFieldKeepsJointImage_holds`), and rank-two elliptic monodromy blocks (`T294`).
4. Upgrade from potentially crystalline to arbitrary de Rham representations (`potentialAutomorphy_deRham_of_weightChange : W0.PotentialAutomorphyAll .dR`, `:26`) via monodromy-at-$p$ lifting (`liftingWithMonodromyAtP_of_changeOfWeight`) and Sen-character/potentially-semistable $p$-adic monodromy (`PadicHodge.local_admissibility_laws`, `T027`).
5. Descend potential automorphy to automorphy over the original totally real or CM field (`ReciprocityAssembly₂.l4`), deduce purity of Hodge–Tate weights (`PureHodgeTateWeights`), automatic oddness of polarizations (`Oddness.lean`: skew-form limits force symmetric multipliers, proving `OddSign` and `OddTwo`), and finally full local-global compatibility at $p$ (`atP`) and away from $p$ (`away`, via Iwahori Eichler–Shimura `polIw`), closing `reciprocityC`.

**Main objects.**

- `ReciprocityAssembly.WeightChangeLevel` (`Reciprocity.RegularWeight.Assembly.Reciprocity.ChangeOfWeight:22`): the 8-clause hypothesis bundle (`fr`, `rdy`, `ring`, `step`, `gal`, `loc`, `seed`, `fin`) encapsulating framed deformation rings, step congruences, and base seeds for a change-of-weight patching step, discharged unconditionally in `WeightStatements.lean`. *New* (internal assembly bundle).
- `RegularReciprocity.SkewFormLimit.chi`, `GroupRingAntiInvolution.blk` (`Assembly.Reciprocity.Oddness:299`, `:394`): group-ring anti-involution blocks and limit characters used to rule out even/symplectic signs for irreducible regular geometric representations over totally real/CM fields. *Variant* of Bellaïche–Chenevier / Patrikis–Taylor sign determination.

**Main theorems.**

- `RegularReciprocity.Top.reciprocity : RegularReciprocity.St.Reciprocity` (`Reciprocity.RegularWeight.Assembly.Reciprocity.Main:35`) and `RegularReciprocity.Top.reciprocityC : RegularReciprocity.St.ReciprocityCompatibleEverywhere` (`Assembly.Reciprocity.FullReciprocity:6`): unconditionally prove bidirectional regular-weight global Langlands reciprocity over every totally real or CM number field $F$, every prime $p$, and every rank $n \ge 1$ — every irreducible continuous `RegGeom` representation $\rho : G_F \to \mathrm{GL}_n(\overline{\mathbb{Q}}_p)$ (for `.pcr`, `.pst`, and `.dR`, without polarization hypothesis!) comes from a regular algebraic cusp form on $\mathrm{GL}_n(\mathbb{A}_F)$ matching at all unramified places away from $p$ and satisfying local-global compatibility at $p$, and conversely every regular algebraic cusp form on $\mathrm{GL}_n(\mathbb{A}_F)$ has a unique irreducible de Rham / potentially semistable $p$-adic Galois representation matching its Satake and Hodge–Tate parameters everywhere, together with `RegularReciprocityRestated.L4`, `RegularFontaineMazur`, `L3irr`, `L3geo .dR`, and `PadicMonodromyTheorem` (`r2` at `Main:12`).
- `ReciprocityAssembly.weight : ChangeOfWeight.T.LiftingWithWeightChange` (`Assembly.Reciprocity.WeightStatements:1812`) and `ReciprocityAssembly.top` (`AutomorphyFromChangeOfWeight:33`): unconditional automorphy lifting with change of weight and its deduction of `ReciprocityBijection .pst ∧ ReciprocityBijection .dR`.

**Uses and used by.** Imports `T015 GaloisRepresentations` (164 edges), `T033 Families` (126), `T029 AutomorphicForms` (106), `T043 HeckeAlgebras` (70), `T027 PadicHodgeTheory` (61), `T007 Functoriality.SmallRank.GaloisRepresentations` (40), `T066 HomologicalAlgebra` (34), `T001` (24), `T279 Statements` (22). Imported by `T015` (13), `T029` (7), `T294 EllipticCurves` (4), `T066` (3), `T024 ArtinConjecture.GaloisFields.AutomorphicForms` (3 — `RegularReciprocity.Top.reciprocity` is directly imported into `ArtinConjecture`!), `T170 ArtinConjecture.AllFieldsProofs.AdelicLevels` (2), `T087 ArtinConjecture.SolubleLayers.AutomorphicForms` (1).

**Results fed.** 48 of 49 modules lie in the import closure of 20+ of the 29 `Results.*` theorems (666 theorems reached via `ArtinConjecture`), serving as the bridge from regular-weight reciprocity over totally real/CM fields into `ArtinConjecture`'s all-fields reciprocity and strong Artin proofs.

---

### T094 `Reciprocity.AllWeights` (512 files, 47,091 lines, 3,734 declarations)

**What it builds.** Extends reciprocity, local-global compatibility, and cohomological purity/weight-monodromy across all weights (including irregular / weight-zero representations) and all number fields, and establishes Faltings' $p$-adic de Rham comparison and the Deligne–Jannsen weight-monodromy conjecture for smooth projective varieties over $p$-adic and number fields. Its eight subfolders are `PadicHodgeTheory` (18,798 lines: `PeriodSheaf`, `DeRhamComparison` via Faltings' almost-purity/toric charts, `TateSenTheory`, `JannsenWeightMonodromy`, `LocalGlobalCompatibility`, `PeriodRingComparison`), `RigidGeometry` (8,182 lines: disc covers, étale charts, normalization, bounded functions), `EtaleCohomology` (5,864 lines: `DelignePurity`, `KisinLocalConstancy` in families, `WeightMonodromy`), `GaloisRepresentations` (5,688 lines: `AutomorphicToGalois`, `FrobeniusSemisimplicity`, `IwahoriSemistable`, `WeightMonodromy`), `Schemes` (3,548 lines: Bertini hyperplane sections in homogeneous coordinates, spreading out, restriction-of-scalars integral models), `AutomorphicForms` (3,514 lines: `Transfers` over all fields, `Descent`, `GaloisConjugates`, `AdmissibleFields`), `HomologicalAlgebra` (1,195 lines: cohomology with operators), and `Assembly` (302 lines).

**Main objects.**

- `ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d f` (`Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.Defs:10`): `SmoothOfRelativeDimension d f` together with existence of $n$ and a **closed immersion** $e : X \hookrightarrow \operatorname{Proj} R[X_0,\dots,X_n]$ over $\operatorname{Spec} R$. **Definition vs. name warning:** `IsVariety d f` means *smooth projective* (not merely smooth proper or separated finite-type) of relative dimension $d$ over $\operatorname{Spec} R$; in `Results/Main.lean:228` (`hasse_weil_smooth_proper`), smooth proper schemes in general are handled by separate clauses (`Proper.GoodReduction`, `Complete.Result`, `ProperChow.Result`, `FiniteType.Whole`), while the last clause uses `IsVariety`.
- `ReciprocityAllWeights.WeightMonodromy₂.IsPureWeilDeligne V w`, `WeightMonodromy` (`GaloisRepresentations.WeightMonodromy.Statement:8`, `:12`): for a continuous finitely ramified de Rham representation $\rho : \operatorname{Gal}(\overline{\mathbb{Q}}/F) \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$ ($r > 0$) that is either irreducible or has equimodular Frobenius eigenvalues at infinitely many primes, there exist integers $m, w \ge 0$ such that the Tate twist $\rho' = \chi_{\mathrm{cyc},\ell}^{-m} \otimes \rho$ has an attached Weil–Deligne representation at every finite place $v \nmid \ell$ and an attached Fontaine ($B_{\mathrm{pst}}$) Weil–Deligne representation at every $v \mid \ell$, and **every** such local Weil–Deligne representation is pure of weight $w$ (`IsPure`: the monodromy filtration $M_\bullet$ of $N$ coincides with the Frobenius weight filtration centered at $w$, $N^i : \mathrm{gr}^W_{w+i} \xrightarrow{\sim} \mathrm{gr}^W_{w-i}$). *Same* as the full global weight-monodromy conjecture for geometric $\ell$-adic representations (including $v \mid \ell$ via Fontaine's functor $D_{\mathrm{pst}}$).
- `ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F` (`GaloisRepresentations.AutomorphicToGalois.ExistenceStatement:7`): for any number field $F$ and any form $f$ on $\mathrm{GL}_n(\mathbb{A}_F)$ with Satake parameters a.e. and $L$-algebraic infinitesimal character (shifted by a real $x \in \mathbb{R}$ to integers, **not** required to be regular or polarized!), attaches a continuous pure weight-$w$ $\ell$-adic Galois representation $\rho : G_F \to \mathrm{GL}_n(\overline{\mathbb{Q}}_\ell)$ matching $f$'s Satake parameters outside a finite set $S$. *Same* as Clozel's general algebraic-to-Galois correspondence for arbitrary (including irregular) weights over arbitrary number fields.

**Main theorems.**

- `ReciprocityAllWeights.EtaleCohomologyOfVarieties.faltingsDeRham : FaltingsDeRham` (`PadicHodgeTheory.DeRhamComparison.FaltingsPadicFields:27`): for every prime $p$, finite extension $F/\mathbb{Q}_p$, smooth projective $f : X \to \operatorname{Spec} F$ (`IsVariety d f`), and degree $i \ge 0$, the $p$-adic étale cohomology representation $\rho$ on $H^i_{\text{ét}}(X_{\overline{F}}, \overline{\mathbb{Q}}_p)$ exists and is a de Rham representation of $G_F$.
- `ReciprocityAllWeights.EtaleCohomologyOfVarieties.WeightMonodromyCohomology.whole` (`Assembly.WeightMonodromy.AllPrimes:10`) and `Closing.whole` (`Assembly.WeightMonodromy.SmoothProjectiveVarieties:25`): unconditionally prove Deligne purity, Kisin local constancy in smooth projective families, Deligne's weight-monodromy conjecture over $p$-adic fields (`OverPAdicFields`, $\ell \neq p$) and Jannsen's $p$-adic weight-monodromy (`JannsenOverPAdicFields`, `JannsenOverNumberFields`), potential semistability at $p$, and purity/weight-monodromy at all places (`AtAllPlaces`) for smooth projective varieties.
- `ReciprocityAllWeights.MainTheorems₅.galois` and `MainTheorems₅.rings` (`Assembly.MainTheorems.PeriodRingsAndGalois:4`, `:7`): unconditionally prove global weight-monodromy `ReciprocityAllWeights.WeightMonodromy₂.WeightMonodromy` (at both $v \nmid \ell$ and $v \mid \ell$), uniqueness of the correspondence, `FontaineLocalGlobalCompatibility` at $v \mid \ell$ (including spherical $\iff$ crystalline), equivalence of Weil–Deligne, de Rham, and period-ring definitions (`RingsAgree`), and `ArtinAllFields.EF.Head`.
- `ReciprocityAllWeights.everyEnd : AutomorphicRepresentation.TransfersOverAllFields.End` (`AutomorphicForms.Transfers.EveryPlace:5`, via `end_of_head` and `FunctorialityAllFields.top`): unconditionally discharges weak automorphic induction and weak unitary base change across all extensions of number fields to prove full functorial transfers over all number fields.
- `GeneralLinearForms.UnderRamanujan.existence_given` (`GaloisRepresentations.AutomorphicToGalois.ExistenceFromRamanujan:25`): constructs $\ell$-adic Galois representations for arbitrary algebraic forms (irregular weights included) over any number field $F$ from the Ramanujan bound and adelic transfers.

**Uses and used by.** Imports `T010 Reciprocity.FontaineMazur` (86 edges), `T054 Functoriality.SmallRank.PadicHodgeTheory` (72), `T032 Functoriality.SmallRank.EtaleCohomology` (52), `T113 PadicHodgeTheory` (23), `T007` (15), `T048 ForMathlib` (10), `T134` (10), `T001` (9). Imported heavily by `T021 Results` (245 edges!), `T277 LocalLanglands` (7), `T025 Motives` (6), `T006 GaussianModel.RankTwo` (4), `T517 BridgeGalois` (4), `T112 UnramifiedPlaces` (3), `T508 BridgeLanglandsGroup` (3).

**Results fed.** Named directly in `Results/Main.lean` (`ReciprocityAllWeights.transfers` in `cusp_forms_are_covers`; `ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety` in `hasse_weil_smooth_proper`; `ReciprocityAllWeights.WeightMonodromy₂.WeightMonodromy` in `weight_monodromy_theorem` Clauses) and 474–512 of its 512 modules sit in the import closure of almost every major `Results.*` theorem (1,409–1,502 theorems reached, peaking at 1,502 in `hasse_weil_smooth_proper`, 1,440 in `weights_zero_one_iff_abelian_varieties`, 1,431 in `automorphic_to_galois`, and 1,069 in `periodRings`).

---

### T010 `Reciprocity.FontaineMazur` (2,177 files, 310,760 lines, 31,483 declarations)

**What it builds.** A 310,760-line standalone engine proving five major arithmetic theorems on $\ell$-adic Galois representations $\rho : \operatorname{Gal}(\overline{F}/F) \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$ of number fields:

1. *Weight-zero finiteness* (`WeightZeroFiniteImage`, `CurvesAndFibres`, `Registers`, `Traces`, `FineMarks`, `Ground`): every continuous finitely ramified representation $\rho : G_K \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$ whose inertia image at every prime above $\ell$ is finite has **finite global image** (`weightZeroImpliesFiniteImage`), settling the weight-zero Fontaine–Mazur conjecture over every number field $K$.
2. *De Rham implies arithmetic and pure* (`DeRham`, 29,343 lines: `Integrality`, `MovingFamily`, `FiniteGeneration`, `Kummer`): every continuous irreducible finitely ramified $B_{\mathrm{dR}}$-admissible (`IsDeRham`) representation $\rho : G_F \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$ is *arithmetic and pure* after a non-negative integer Tate twist $q_{\mathfrak{p}}^m$ — i.e., for all $\mathfrak{p} \notin S$ the Frobenius characteristic polynomials have coefficients in $\mathcal{O}_E$ for a fixed number field $E$ and all complex roots of absolute value $(N\mathfrak{p})^{w/2}$ (`geometricRepresentationsAreArithmetic`, deduced from `DeRham.latticesAreIntegral` and `uPlus`).
3. *Weight-monodromy for pure representations* (`WeightMonodromy`, `Local`, 58,055 lines): every continuous pure weight-$w$ representation $\rho : G_F \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$ satisfies the weight-monodromy theorem at every prime $\mathfrak{q} \nmid \ell$ (`weightMonodromyForPureRepresentations`), including open-subgroup exponential monodromy $\rho(\tau) = \exp(c N)$ on inertia and the hard-Lefschetz bijection $N^i : V_{w+i} \xrightarrow{\sim} V_{w-i}$.
4. *Automorphy and local-global compatibility of pure and geometric representations* (`Automorphy`, 40,825 lines; `Conclusions.{Automorphy,Parameters,EveryPlace,EveryField}`): proves that every pure $\ell$-adic representation over $\mathbb{Q}$ corresponds to a unitary tempered real-isobaric sum on $\mathrm{GL}_r(\mathbb{A}_{\mathbb{Q}})$ (`automorphic`), that every irreducible finitely ramified de Rham representation over $\mathbb{Q}$ corresponds after a Tate twist to a unitary cuspidal representation matching local Weil–Deligne/Fontaine parameters at *every* prime including $p = \ell$ and $\infty$ (`haveTheirForms`, `matchEverywhere`), and descends Hodge–Tate weights and extends to every number field given transfers (`weightsDescend`, `everyPlaceIfTransfers`).
5. *Hasse–Weil $L$-functions with true ramified factors, RH, pole order, and Sato–Tate* (`Automorphy.HasseWeil`, `SatoTate`): proves that for every pure weight-$w$ representation $\rho$ over any number field $F$, its Hasse–Weil $L$-function — built with the **exact** inertia-coinvariant/invariant characteristic polynomials $\det(1 - \rho(\sigma_{\mathfrak{p}}^{-1})|_{V^{I_{\mathfrak{p}}}} (N\mathfrak{p})^{-w/2-s})$ at all $\mathfrak{p} \nmid \ell$ and true $\ell$-Euler and $\Gamma_{\mathbb{R}}$-factors — extends to a function $\xi(s)/(s(s-1))^m$ with $\xi$ entire, $\xi(s) = \varepsilon \overline{\xi(1-\bar{s})}$, $|\varepsilon|=1$, **all zeros of $\xi$ on $\operatorname{Re}(s) = 1/2$**, and exact pole multiplicity $m$ equal to the number of Jordan–Hölder constituents trivial on $G_F$ up to $\chi_{\mathrm{cyc},\ell}^{-w/2}$ ($m=0$ whenever $w$ is odd) (`hasseWeilTrue`, plus `SatoTate.Statement` equidistribution in maximal compact subgroups of the Zariski closure).

**Main objects.**

- `FontaineMazurTheory.IsDeRham ρ` (`Reciprocity.FontaineMazur.DeRham.Statement:24`): for $\rho : \operatorname{Gal}(\overline{F}/F) \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$, for every embedding $e : \overline{F} \hookrightarrow \overline{\mathbb{Q}}_\ell$, the $B_{\mathrm{dR}}$-span of the Galois-invariant vectors in $B_{\mathrm{dR}} \otimes_{\mathbb{Q}_\ell} \overline{\mathbb{Q}}_\ell^r$ (under compatible lifts of $g \in G_{\mathbb{Q}_\ell}$ to $B_{\mathrm{dR}}$-automorphisms) is the full space $B_{\mathrm{dR}} \otimes_{\mathbb{Q}_\ell} \overline{\mathbb{Q}}_\ell^r$. Note: `DeRhamPeriods ℓ` imports `PeriodRingTheory.BdR ℓ` from `T113 PadicHodgeTheory`, and because $V = \overline{\mathbb{Q}}_\ell^r$ carries scalar action of $\overline{\mathbb{Q}}_\ell$ while tensoring is over $\mathbb{Q}_\ell$, check in `PeriodRingsAndGalois` (`DeRhamDefinitionsAgree`) that `T094` proves equivalence of this definition with standard finite-extension $B_{\mathrm{dR}}$-admissibility.
- `FontaineMazurTheory.weightSpace Φ q k` (`WeightMonodromyStatement:7`): the sum of generalized eigenspaces of $\Phi \in M_r(L)$ for eigenvalues $\alpha \in L$ that are algebraic integers (`IsIntegral ℤ α`) all of whose $\mathbb{Q}$-conjugates in $\mathbb{C}$ have absolute value $q^{k/2}$. *Variant:* restricts to integral Weil $q$-numbers of exact pure weight $k$ in all complex embeddings.
- `FontaineMazurTheory.SatoTate.algebraicGroup ι ρ`, `SatoTate.Law ι ρ` (`SatoTate.Statement:59`, `:71`): the complex Zariski-like algebraic envelope in $\mathrm{GL}_r(\mathbb{C})$ cut out at $t=1$ by polynomials vanishing on $\{(\iota(\rho(\sigma)), \iota(\chi_{\mathrm{cyc},\ell}(\sigma))) : \sigma \in G_F\}$ (the kernel-of-cyclotomic slice $G^1$ of the motivic/algebraic monodromy group, as in Serre's formulation of Sato–Tate!), its conjugacy class of maximal compact subgroups $K$, and Haar-measure equidistribution of unitary parts of Frobenius elements ordered by $N\mathfrak{p} \le X$. *Same* as Serre's general Sato–Tate law.

**Main theorems.**

- `FontaineMazurTheory.weightZeroImpliesFiniteImage : WeightZeroImpliesFiniteImage` (`Reciprocity.FontaineMazur.WeightZeroFiniteImage:17`; statement `WeightZeroStatement:7`): for any number field $K$, prime $\ell$, and continuous $\rho : G_K \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$ ramified at only finitely many primes of $\mathcal{O}_K$ such that $\rho(I_{\mathfrak{P}})$ is finite for every maximal ideal $\mathfrak{P} \mid \ell$ of $\mathcal{O}_{\overline{K}}$, the global image $\operatorname{im}(\rho)$ is finite.
- `FontaineMazurTheory.geometricRepresentationsAreArithmetic : GeometricRepresentationsAreArithmetic` (`Reciprocity.FontaineMazur.DeRham.Main:21`; statement `DeRham.Statement:34`): for any number field $F$, prime $\ell$, and continuous irreducible finitely ramified de Rham representation $\rho : G_F \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$, there exist a number field $E \hookrightarrow \overline{\mathbb{Q}}_\ell$, integers $m, w \ge 0$, a finite set $S$ of places of $F$, and polynomials $P_{\mathfrak{p}} \in \mathcal{O}_E[X]$ whose complex roots all have absolute value $(N\mathfrak{p})^{w/2}$ such that $\det(X - (N\mathfrak{p})^m \rho(\operatorname{Frob}_{\mathfrak{p}}^{-1})) = j(P_{\mathfrak{p}})$ for all $\mathfrak{p} \notin S$.
- `FontaineMazurTheory.weightMonodromyForPureRepresentations : WeightMonodromyForPureRepresentations` (`Reciprocity.FontaineMazur.WeightMonodromy:7`; statement `WeightMonodromyStatement:12`): for any pure weight-$w$ representation $\rho : G_F \to \mathrm{GL}_r(\overline{\mathbb{Q}}_\ell)$ over a number field $F$ and any prime $\mathfrak{q} \nmid \ell$ of $F$, $\bigoplus_{i \in \mathbb{Z}} V_{w+i}(\rho(\operatorname{Frob}_{\mathfrak{q}}^{-1})) = \overline{\mathbb{Q}}_\ell^r$ and there is a nilpotent matrix $N$ realizing $\rho$ via $\exp(c N)$ on an open subgroup of inertia $I_{\mathfrak{Q}}$ such that $N^i : V_{w+i} \to V_{w-i}$ is a bijection for every $i \ge 0$.
- `FontaineMazurTheory.automorphic` (`Conclusions.Automorphy:11`), `haveTheirForms` (`Conclusions.Parameters:10`), `matchEverywhere` (`Conclusions.EveryPlace:5`), and `hasseWeilTrue : HasseWeilWithTrueFactors` (`Conclusions.Parameters:11`; statement `Automorphy.HasseWeil.EulerFactors.Statement:17`): unconditionally prove automorphy of pure representations over $\mathbb{Q}$, full local-global automorphy of irreducible geometric representations over $\mathbb{Q}$, and analytic continuation, functional equation, exact pole order at $s \in \{0,1\}$, and the **Riemann Hypothesis** ($\xi(s)=0 \implies \operatorname{Re}(s)=1/2$) for the completed Hasse–Weil $L$-function (with true inertia-invariant local factors at all $\mathfrak{p} \nmid \ell$) of every pure $\ell$-adic Galois representation over every number field $F$.

**Uses and used by.** Imports `T048 ForMathlib` (157 edges), Mathlib (96), `T080 GaussianModel.AbcAndZeta` (51), `T001 Functoriality.SmallRank.AutomorphicForms` (40), `T019 Functoriality.SmallRank.LFunctions` (24), `T104` (16), `T038` (13), `T007` (12), `T113 PadicHodgeTheory` (12), `T061 Functoriality.SmallRank.EllipticCurves` (12), `T462 AlgebraicGeometry...EllipticCurves` (12). Imported directly by `T021 Results` (96 edges), `T094 Reciprocity.AllWeights` (86), `T113 PadicHodgeTheory` (18), and `T006 GaussianModel.RankTwo` (1).

**Results fed.** Named **directly** in `Results/Main.lean`: `FontaineMazurTheory.hasseWeilTrue` in `purity_and_riemann_hypothesis` (`Results/Main.lean:149`, hence also `riemannForMotives`) and `FontaineMazurTheory.weightZeroImpliesFiniteImage` in `artin_type_implies_artin` (`Results/Main.lean:208`, hence also `eigenvalueOneQuarter`); and `Results/Main.lean` directly imports `Reciprocity.FontaineMazur.Conclusions.Automorphy`, `Conclusions.EveryField`, and `DeRham.Main`. All 2,177 modules lie in the import closure of 21+ `Results` theorems; above-baseline theorem reach peaks in `weights_zero_one_iff_abelian_varieties` and `section_conjecture_theorem` (3,989 theorems reached), `arithmetic_representations_de_rham` (3,438), and `purity_and_riemann_hypothesis` (3,426).

---
### T015 `Reciprocity.RegularWeight.GaloisRepresentations` (410 files, 235,323 lines, 17,842 declarations)

**What it builds.** The Galois-side and automorphy-lifting core of `Reciprocity.RegularWeight`, proving polarized and non-polarized automorphy lifting, change-of-weight deformation chains, Iwahori Eichler–Shimura congruence relations, de Rham potential automorphy, and the deduction of the full local Langlands correspondence from supercuspidal correspondence. Major subpackages include `TensorInduction` (13,841 lines: multiplicative/tensor induction and Jordan-type invariance), `DeRhamCase` (11,350 lines) and `DeRhamPotentialAutomorphy` (potential automorphy for de Rham representations), `DeformationPaths` (11,317 lines) and `WeightChains` (paths between local crystalline/semistable points across weights), `PolarisedPair` (10,542 lines), `AutomorphyLifting` (10,490 lines), and `PolarisedLifting` (polarized Taylor–Wiles–Kisin patching), `FramedDeformations` (10,082 lines: local/global framed deformation rings and tangent bounds), `TraceLimits` (9,004 lines: pseudorepresentation/trace-polynomial limits), `IwahoriPatching` (8,121 lines) and `IwahoriCongruence` (Iwahori Hecke polynomial annihilation), `RankTwoBlocks` (7,986 lines) and `SteinbergBlocks` (block-diagonal residual seeds), `SymmetricPowerProducts` (7,835 lines), `CrystallinePotentialAutomorphy` (7,282 lines), `TorsionLimits` (6,904 lines), `WeightedPoints`, and `LocalGlobal` / `LocalGlobalAtP`.

**Main objects.**

- `FramedDeformation.IsSymmetricPerfectPairing`, `PolarisedHypothesesAwayFromEll`, `LocalRepCondition`, `crystallineBoxCondition` (`PolarisedLifting.Statement:18`–`:74`): integral symmetric pairings $X \in \mathrm{GL}_m(\mathcal{O}_\ell)$ ($X^T = X$) with $\epsilon_\ell(g)^{m-1} \rho(c g c) X \rho(g)^T = X$ on $G_L$, regular-semisimple spanning conditions in the cyclotomic tower (`RegularSemisimpleElements`), local inertial alignment and vanishing of $G_{L_v}$-intertwiners between $\rho$ and $\rho'(1)$ away from $\ell$, and abstract local deformation conditions `LocalRepCondition` (with invariance `Inv`, transport `Tr`, closedness `Cut`, and tangent bound `TanAt`), specialized to crystalline representations with Hodge–Tate weights in $[a,b]$ (`crystallineBoxCondition l m lo hi`). *Same* mathematical input as Clozel–Harris–Taylor / Thorne polarized automorphy lifting, formulated directly on matrix representations over $\mathcal{O}_{\overline{\mathbb{Q}}_\ell}$ (`Ol l`) without passing through groupoid-valued functor categories.
- `EichlerShimuraIwahori.IwN`, `CharpolyFrobeniusIwahori`, `TracePolynomialIdentityLimit` (`IwahoriCongruence.Statement:19`, `:29`, `:82`): `IwN` asserts nilpotent annihilation of the normalized Hecke polynomial evaluated at $\rho(\operatorname{Frob}_v^{-1})$ together with unipotence of inertia $(\rho(s)-1)^N = 0$ at an Iwahori place $w \nmid p$ split over $E_0$; `CharpolyFrobeniusIwahori` upgrades this for regular algebraic conjugate-self-dual cusp forms to *exact* Frobenius characteristic polynomial equality with the normalized Iwahori-refinement Hecke polynomial; `TracePolynomialIdentityLimit` passes trace and matrix-polynomial nilpotence identities through mod-$\ell^m$ congruence limits. *Variant* of local-global compatibility at Iwahori places via $p$-adic density of supercuspidal-at-$w_0$ forms on definite unitary groups (`FsI`).

**Main theorems.**

- `FramedDeformation.pZero : T.PolarisedLiftingPotCrystalline` and `liftX_crystalline_of_avoidField` (`PolarisedLifting.Main:10`–`:11`): proves potentially crystalline polarized automorphy lifting in arbitrary rank $m$ from definite unitary systems and tower descent.
- `FramedDeformation.galoisSetting_of_stepCongruent` (`WeightChains.Main:19`): constructs the global Galois Taylor–Wiles chain data (`ChangeOfWeightGaloisSetting`) linking two weights via linear/elementary deformation paths and tangent-space dimension bounds.
- `WeightedShifting.weightedPointsKillIdeal_of_hypotheses` (`WeightedPoints.Main:20`): proves that Galois points produced by degree-shifted torsion cohomology annihilate the target Hecke ideal via resultant/Bézout prime-power bounds at comparison and Taylor–Wiles primes.
- `EichlerShimuraIwahori.laws_holds : Laws p` (`CongruenceRelation.CentralCharacters:262`): establishes the crystalline Frobenius determinant and annihilation laws used across `Reciprocity.RegularWeight` and `ArtinConjecture`.
- `LocalCorrespondence.dic : Dic` and `LocalCorrespondence.local_langlands_of_supercuspidal_correspondence` (`LocalGlobal.WeilDeligneTwists:1176`, `:1185`): deduces the full local Langlands correspondence `LLC` (existence, Henniart uniqueness, $\varepsilon$-factor and Rankin–Selberg compatibility, and $\operatorname{Aut}(\mathbb{C})$-naturality) from the supercuspidal correspondence via Bernstein–Zelevinsky induction.

**Uses and used by.** Imports `T007 Functoriality.SmallRank.GaloisRepresentations` (421 edges), `T027 PadicHodgeTheory` (199), `T054 Functoriality.SmallRank.PadicHodgeTheory` (165), `T029 AutomorphicForms` (132), `T001` (108), `T033 Families` (83), `T279 Statements` (75), `T043 HeckeAlgebras` (66), `T207` (66), `T143` (55), `T164` (52). Imported by `T225 Assembly` (164), `T027` (133), `T029` (92), `T043` (74), `T033` (74), `T294 EllipticCurves` (51), and directly by `ArtinConjecture` (`T024`=24, `T078`=18, `T109`=15, `T119`=14, `T023`=12) and `T035 Functoriality.Statements` (17).

**Results fed.** 403 of 410 modules lie in the import closure of 20+ `Results.*` theorems (12,817 theorems reached across the main reciprocity/$L$-function `Results`, plus 28 in `shtukas_definition` and 4 in `genericTempered`/`points_are_zeros_definition`).

---

### T027 `Reciprocity.RegularWeight.PadicHodgeTheory` (248 files, 172,171 lines, 13,788 declarations)

**What it builds.** The local $p$-adic Hodge theory engine supporting regular-weight reciprocity, change-of-weight patching at $p$, and crystalline/semistable local-global compatibility. Its subpackages cover $(\varphi,\Gamma)$-modules and slope filtrations (`PhiModules`, 16,778 lines), period rings and invariants (`PeriodData`, 12,577 lines; `SemistablePeriods`, 10,261 lines; `PeriodModules`, 8,937 lines; `TateSen`, 7,809 lines), Berger's $p$-adic monodromy theorem (`Comparison`, `DeRhamClasses`, 9,535 lines; `DeRhamFamilies`), crystalline Frobenius characteristic polynomials from $A_{\max}/p^n$ cohomology on perfect test objects (`CrystallineClasses`, `CrystallineFrobenius`, `CrystallineRings`), crystalline-box deformation rings and tangent bounds (`CrystallineBox`, `TangentBound`, `Polytope`, `NewtonHodge`), semistable families and Weil–Deligne purity (`SemistableFamilies`, 7,084 lines; `SemistableBase`, 6,676 lines; `SemistableLattices`, 6,387 lines; `SemistableDeformations`), and change-of-weight / diagonal points at $p$ (`WeightChangeAtP`, 9,850 lines; `ExactWeights`, 7,630 lines; `TriangularPaths`, 7,012 lines; `DiagonalPoints`, 6,645 lines; `PotentiallyCrystalline`; `BlockWeights`; `RefinedPoints`; `TorsionLimits`).

**Main objects.**

- `EichlerShimuraIwahori.BQ p`, `HasFrobeniusMatrix`, `MHh`, `CrystallineClassesSatisfyRelations` (`CrystallineFrobenius.Statement:13`–`:24`, `CrystallineClasses.Statement:20`–`:81`): $B_Q(p) = \overline{\mathbb{Q}}_p \otimes_{\mathbb{Z}_p} B_{\mathrm{cris}}$, Frobenius-matrix realization $W^{\varphi^f} = W A$ on $H$-invariant $B_Q$-frames, and functor-category Ext cohomology `FunctorExtGroup` of `AmaxModPowFunctor p n` ($A_{\max}/p^n$) over the category of elements of schemes on `PerfectTestObject p`, transferring geometric Frobenius correspondence relations on integral Shimura models into polynomial annihilation on $D_{\mathrm{cris}}$. *Variant* of Faltings / Scholze perfectoid-$A_{\inf}$/$A_{\max}$ crystalline comparison, built via `FunctorExtGroup` on perfect test algebras.
- `SemistableCompatibility.T.WeilDeligneLaws`, `SemistableLocalLaws`, `IwahoriDegreeShifting` (`SemistablePeriods.Defs:227`, `SemistableDeformations.PurityStatements:78`, `WeightChangeAtP.DegreeShiftingStatement:14`): packages existence, conjugacy uniqueness, tensor/dual/symmetric-power compatibility, and Jordan-rank purity of Fontaine's Weil–Deligne functor on $B_{\mathrm{st}}$-admissible representations, together with all-weight torsion-box degree shifting at Iwahori level above $p$.

**Main theorems.**

- `RegularReciprocity.berger : BergerDeRhamPotSemistable` (`Comparison.BergerTheorem:5`): proves Berger's $p$-adic monodromy theorem — every local de Rham representation $\rho$ on an open subgroup $H \le G_{\mathbb{Q}_p}$ becomes $B_{\mathrm{st}}$-semistable on an open subgroup $H' \le H$ (via `PhiModuleTheory.mono` and `PadicHodgeComparison.deRham_iff₂`/`semistable_iff₂`).
- `SemistableCompatibility.A.weilDeligneLaws_holds` (`SemistableFamilies.PeriodMatrixLaws:17`) and `SemistableCompatibility.Main0.locS : T.SemistableLocalLaws` (`SemistableFamilies.SymmetricPowerPurity:894`): prove the full Weil–Deligne functor and purity/symmetric-power/block-diagonal laws for potentially semistable $p$-adic representations at every prime $p$.
- `EichlerShimuraIwahori.CrystallineFrobeniusInjective.fix_all : FixPhi p` and `CrystallineFrobeniusSpan.span : Span p` (`CrystallineFrobenius.Statement:196`, `:302`): prove Galois-fixed Frobenius-iterate invariance on $B_Q$ and $B_{\max}^+$ and $B_{\mathrm{cris}}$-spanning deduction of matrix Frobenius relations on $D_{\mathrm{cris}}$.
- `PhiModuleTheory.T.deRhamBasis_laws` (`DeRhamFamilies.HodgeTateOperations:463`): establishes basis and Hodge–Tate weight laws for de Rham $(\varphi,\Gamma)$-modules in families.

**Uses and used by.** Imports `T054 Functoriality.SmallRank.PadicHodgeTheory` (384 edges), `T015 GaloisRepresentations` (133), `T007` (94), `T029 AutomorphicForms` (53), `T048 ForMathlib` (22), `T164` (14), `T132` (12), `T001` (10), `T279` (9). Imported by `T015` (199), `T109 ArtinConjecture.AllFieldsProofs.CrystallineLifting` (86), `T033 Families` (76), `T225 Assembly` (61), `T043 HeckeAlgebras` (49), `T119 ArtinConjecture.GaloisFields.PadicHodgeTheory` (35), `T029` (34), `T294` (24).

**Results fed.** All 248 modules lie in the import closure of 20+ `Results.*` theorems (9,641 theorems reached uniformly across the main reciprocity, weight-monodromy, de Rham, and Hasse–Weil `Results`).

---

### T029 `Reciprocity.RegularWeight.AutomorphicForms` (285 files, 157,089 lines, 12,661 declarations)

**What it builds.** Constructs the automorphic cohomology and boundary-devissage side of regular-weight reciprocity for $\mathrm{GL}_n$, quasi-split unitary groups, and definite unitary groups over CM fields. Its subpackages cover Siegel parabolic and Borel–Serre boundary cohomology and annihilators (`SiegelParabolic`, 17,020 lines; `BoundaryFaces`, 6,126 lines; `BoundaryAnnihilator`, 5,646 lines; `BoundaryCohomology`, 5,362 lines), de Rham, harmonic-form, and Matsushima–Murakami–Wigner cohomology of $\mathrm{GL}_n$ (`DeRhamCohomology`, 12,772 lines; `GeneralLinearCohomology`; `HarmonicForms`), cusp forms and interior cohomology on unitary groups (`UnitaryCusps`, 11,174 lines; `DefiniteUnitary`, 9,530 lines; `QuasiSplitUnitary`, 7,764 lines; `UnitaryCuspForms`), non-polarizable torsion/interior-class shifting (`NonPolarizable`, 10,525 lines), cyclic/quadratic `BaseChange` (7,434 lines), Iwahori Hecke operators, refinements, and local-global compatibility (`IwahoriOperators`, 6,116 lines; `IwahoriLevel`, 5,930 lines; `IwahoriCompatibility`), `Eigensystems` (6,098 lines), `TaylorWilesLevel`, and `AutomorphyLifting`.

**Main objects.**

- `AutomorphicCohomology.coefficientModule`, `coefficientCohomology`, `WignerLemmaHarmonicForms`, `HarmonicEigenformIsEisenstein` (`DeRhamCohomology.Defs:36`–`:37`, `GeneralLinearCohomology.Main:112`, `:164`): algebraic highest-weight coefficient modules and their arithmetic-group / de Rham cohomology on locally symmetric spaces for $\mathrm{GL}_n(\mathbb{A}_E)$ and quasi-split unitary groups, paired with Wigner's lemma (Casimir/center annihilation forces cohomology to live in harmonic forms of matching infinitesimal character) and Franke/Borel–Garland identification of square-integrable/moderate-growth harmonic eigenforms. *Same* mathematical objects as Franke and Clozel–Harris–Taylor/Scholze Locally Symmetric Space cohomology.
- `NonPolarizableAndCovers.J.NonPolarizableStatements`, `DsB` (`NonPolarizable.Main:38`–`:41`): the 20-clause package (`faceVanishingWithCoefficients`, `parabolicAnnihilationOfInputs`, `boundaryVirtualTraceInduction`, `virtualTracesFromGaloisPoints`, `eigenclassExistenceOfInputs`) producing virtual trace / Galois representations from torsion interior classes of $\mathrm{GL}_n$ without self-duality, by annihilating boundary strata of the Borel–Serre / Siegel parabolic tower with commuting Hecke operators (following Scholze, *On torsion in the cohomology of locally symmetric varieties*, 2015).
- `NormFunctor.C.LiftPhiY` (`AutomorphicForms.AutomorphyLifting.Statement:18`): change-of-weight automorphy-lifting criterion over CM extensions avoiding a prescribed field $Y$ (`IsAvoidField K Y`), transferring automorphy from a break-free diagonalizable seed representation $(R', \pi')$ spherical above $p$ to $R$ of new regular Hodge–Tate weight $\mu$ via `DegreeShiftingAllWeights`.

**Main theorems.**

- `AutomorphicCohomology.main` (`GeneralLinearCohomology.Main:179`), `wignerLemmaHarmonicForms_holds` (`:164`), `psiN_holds : HarmonicEigenformIsEisenstein` (`:147`), and `cohIso_holds : CohIso` (`DeRhamCohomology.Defs:862`): unconditionally prove the comparison between regular algebraic cusp/isobaric forms on $\mathrm{GL}_{n+1}(\mathbb{A}_E)$ and interior/full arithmetic-group de Rham cohomology (`A2i`, `A2o`), finite generation and Hecke-eigensystem decomposition (`FrN`, `FSEx`), and Wigner's lemma.
- `NonPolarizableAndCovers.J.nonPolarizableStatements_holds`, `ext_holds`, and `geoN0_of_interior_regular_limit` (`NonPolarizable.Main:28`–`:43`): establish the boundary annihilation and interior virtual-trace package constructing Galois representations for non-polarizable regular algebraic cohomology classes on $\mathrm{GL}_n$.

**Uses and used by.** Imports `T043 HeckeAlgebras` (211 edges), `T066 HomologicalAlgebra` (171), `T001 Functoriality.SmallRank.AutomorphicForms` (165), `T007` (130), `T015 GaloisRepresentations` (92), `T033 Families` (71), `T017 Functoriality.SmallRank.TraceFormula` (60), `T038` (55), `T279` (47), `T042` (44). Imported by `T015` (132), `T043` (126), `T225 Assembly` (106), `T066` (83), `T024 ArtinConjecture.GaloisFields.AutomorphicForms` (57), `T027` (53), `T033` (38), `T215` (21), `T264 ArtinConjecture.AllFieldsProofs.AutomorphicForms` (17).

**Results fed.** All 285 modules lie in the import closure of 20+ `Results.*` theorems (8,875 theorems reached across the main reciprocity and $L$-function `Results`).

---

### T033 `Reciprocity.RegularWeight.Families` (287 files, 146,325 lines, 11,036 declarations)

**What it builds.** Builds $p$-adic families of overconvergent / completed / patched arithmetic cohomology modules, classicality theorems, ultraproduct patching functors, and Dwork-family residual monodromy bridges for change-of-weight automorphy lifting. Its major subpackages are `Classicality` (23,315 lines: strict maps, Bruhat-cell and unipotent cohomology, finite-slope classicality comparison between distribution modules and algebraic highest-weight modules), `Patching` (20,844 lines: Ultraproduct powers, prime uniqueness, torsion-free finiteness, finite-slope patched functors), `ChangeOfWeight` (9,100 lines: coefficient functors, Euler-length invariance across weights, non-polarized base change) and `WeightChange` (8,794 lines: step rings and standard modules), `Monodromy` (7,334 lines: Dwork-family integral monodromy, Jacobi-sum trace congruences at $p$ and $p=2$, adjoint Burnside irreducibility, and symmetric polarization multiplier signs), `UnitTorsion` (6,491 lines), `ClassicalModules` (6,457 lines), `GaloisDeformations` (6,383 lines), `WeightFlag` (5,725 lines), `RefinedPoints` (4,986 lines), `DistributionModules` (4,857 lines) and `Distributions` (3,528 lines), `BoundaryCohomology` (3,775 lines), `SiegelStratum` (3,639 lines), `PatchedFunctor` (3,487 lines), `DeRhamComplex` (3,450 lines), `GenericRoots`, `InitialPoint`, and `LimitPoints`.

**Main objects.**

- `Classicality.ConcretePatchedFunctor`, `PowerSeriesCellFamily`, `MonoidActionMatrices`, `CoefficientRingConditions` (`SiegelStratum.GeneralLinearDatum:58`, `SiegelStratum.TwistedDatum:120`, `Classicality.StrictMapsAndIsogenies:301`, `:564`): concrete realization of `ChangeOfWeight.PatchedFunctor` via ultraproducts of Taylor–Wiles-level arithmetic cohomology with analytic/distribution and power-series cell coefficients acted on by local Iwahori submonoids. *Variant* of Emerton completed cohomology / Urban–Hansen overconvergent patched modules, combined with ultraproduct Taylor–Wiles–Scholze patching.
- `DeRhamReciprocity.MonodromyResidualImage.IntegralFamilyMonodromy`, `PolarisationMatrixSymmetric` (`Families.Monodromy.Statement:24`, `:1367`): integral $\mathcal{O}_\ell$-valued monodromy representations on Dwork pencil families over function fields and Jacobi-sum trace estimates forcing residual adjoint irreducibility and symmetric (+1) polarization multipliers. *Same* mathematical role as Harris–Shepherd-Barron–Taylor / Patrikis–Taylor Dwork-family potential automorphy seeds, extended to all ranks.

**Main theorems.**

- `Classicality.zMid_thm : T.AutomorphicCellExistence` and `a2Core_of` (`Families.SiegelStratum.Main:17`, `:19`): proves existence of automorphic interior/Siegel-stratum Hecke cells from the zigzag exact sequence on the boundary of the unitary Shimura variety and classicality of finite-slope cochain towers.
- `ReciprocityAssembly.nearOf_holds`, `ballOf_holds`, `deRhamOnBase_holds`, `needGGlue_holds` (`Families.GenericRoots.Main:5`–`:18`): prove norm-ball bounds on patched deformation rings, de Rham admissibility on base loci from partial weight sums, and genericity gluing across weight-descent steps.
- `ChangeOfWeight.IwahoriHeckeAction.stable_filtration_step` (`ChangeOfWeight.CoefficientFunctor:2291`): proves Iwahori–Hecke stability of the open filtration steps on profinite coefficient modules used to compare Euler lengths between weights.

**Uses and used by.** Imports `T279 Statements` (121 edges), `T066 HomologicalAlgebra` (101), `T007` (92), `T027 PadicHodgeTheory` (76), `T015 GaloisRepresentations` (74), `T043 HeckeAlgebras` (63), `T143 Algebra` (55), `T029 AutomorphicForms` (38), `T164` (24), `T435 RigidGeometry` (20), `T135 PadicGroups` (20). Imported by `T225 Assembly` (126), `T043` (103), `T015` (83), `T029` (71), `T066` (34), `T279` (29), `T109 ArtinConjecture.AllFieldsProofs.CrystallineLifting` (18), `T200 Analysis` (12).

**Results fed.** 275 of 287 modules lie in the import closure of 20+ `Results.*` theorems (7,307 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T043 `Reciprocity.RegularWeight.HeckeAlgebras` (210 files, 119,381 lines, 9,486 declarations)

**What it builds.** Constructs the local and global Hecke algebras, diamond group rings, Iwahori–Hecke intertwiners, parahoric weight-swap chains, interior-cohomology kernel operators, and ordinary-locus flag counts that link the Galois deformation rings of `T015`/`T033` to the automorphic and Shimura-variety cohomology of `T029`/`T062`/`T067`. Its subpackages are `TaylorWilesLevel` (19,689 lines: patched Hecke algebras, diamond Laurent rings, freeness over diamond algebras away from Taylor–Wiles primes, trace-Hecke compatibility), `IwahoriHecke` (12,123 lines: Bernstein/Iwahori–Matsumoto relations and intertwiners) and `IwahoriBruhat` (4,901 lines) / `IwahoriFaces` (4,034 lines), `OrdinaryCount` (11,427 lines: point and flag-isogeny degree counts on ordinary PEL strata), `ParahoricLevel` (7,853 lines: parahoric fixed vectors and swap-path chains across weights), `SatakeMaps` (5,850 lines) and `SatakeValues` (3,703 lines: generic nonvanishing Hecke elements), `KernelOperators` (5,620 lines: commuting Hecke kernel operators isolating interior cohomology), `SiegelParabolic` (5,105 lines), `Refinements` (4,963 lines: refinement swaps), `DoubleCosets` (4,502 lines), `PatchedPoints` (3,698 lines), `CosetSums` (3,595 lines), `Congruences`, `InducedModules`, and `PatchedCohomology`.

**Main objects.**

- `NormFunctor.DiamondLaurentRing.DiamondLaurentExponent`, `FramedDeformation.DefiniteUnitaryForms.PlacesAwayFromTaylorWiles` (`TaylorWilesLevel.PatchedHeckeAlgebra:1014`, `TaylorWilesLevel.FreeModule:271`): Laurent/group-ring variables encoding the inertial diamond operators $\Delta_{Q_n} \cong \prod_{v \in Q_n} k(v)^\times(p)$ at Taylor–Wiles primes, over which definite-unitary and patched cohomology modules are free. *Same* as classical Taylor–Wiles diamond group algebras $\mathcal{O}[\Delta_Q]$.
- `UnitaryVanishing.FlagLevelScheme`, `ModuliProblemHypotheses`, `IsogenyChainsAtPoint` (`OrdinaryCount.StandardFlag:82`, `:165`; `Degrees:178`): flag-level schemes over PEL Shimura models parametrizing chains of prime-to-$\ell$ / $p$-power subgroup kernels on the universal $\mathcal{O}$-abelian scheme, with explicit degree formulas on the ordinary stratum. *Same* as Mantovan / Caraiani–Scholze Igusa/flag-level correspondence data.
- `SemistableCompatibility.ParahoricLifting.T.SwapPathChain` (`ParahoricLevel.SwapChainStatement:9`): multi-step chain $X_0,\dots,X_{K_s}$ of parahoric weight-step data transporting a Hecke–Galois linked prime ideal $P \subset \mathbb{T}$ across refinement swaps (`Relation.ReflTransGen (Sw s)`) while preserving non-Eisenstein support (`Good`) and congruence depth $c_s$. *New* (explicit combinatorial chain formalizing parahoric refinement-swap continuation on patched Hecke algebras).

**Main theorems.**

- `Classicality.InteriorCohomologyKernel.kerEx_holds : KerEx` (`KernelOperators.Existence:65`): constructs commuting polynomial Hecke kernel operators $\beta(x)_{n,i}$ on classical module towers whose eigenvalues factor through discriminant polynomials of normalized $U_p$-refinement ratios, isolating interior from boundary cohomology.
- `WeightedShifting.LocalHeckeOperators.mem_prod` (`SatakeMaps.LocalHeckeOperators:40`): closure and product laws for spherical/parabolic local Hecke operators away from $S$.

**Uses and used by.** Imports `T029 AutomorphicForms` (126 edges), `T033 Families` (103), `T015 GaloisRepresentations` (74), `T066 HomologicalAlgebra` (62), `T027 PadicHodgeTheory` (49), `T001` (39), `T007` (38), `T090 Functoriality.SmallRank.HeckeAlgebras` (38), `T279` (34), `T038` (29), `T143` (26). Imported by `T029` (211), `T225 Assembly` (70), `T015` (66), `T033` (63), `T066` (43), `T062 ModuliSpaces` (35), `T122 AbelianVarieties` (17), `T135 PadicGroups` (15).

**Results fed.** 209 of 210 modules lie in the import closure of 20+ `Results.*` theorems (7,036 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T062 `Reciprocity.RegularWeight.ModuliSpaces` (110 files, 81,813 lines, 5,751 declarations)

**What it builds.** Constructs integral and Iwahori-level PEL unitary Shimura variety towers, their Hodge bundles and Hasse invariants, prime-to-$\ell$ and Frobenius Hecke correspondence schemes, and complex/analytic uniformization over Hermitian symmetric domains, feeding both the Iwahori Eichler–Shimura congruence relation (`polIw` in `T225`) and Caraiani–Scholze generic middle-degree torsion vanishing (`IwahoriModel.van`, closed in `T067`). Its ten subfolders are `IwahoriModel` (18,348 lines: flat projective normal integral models `ITower` over localized rings of integers $\mathcal{O}_{k,(w)}$ at Iwahori level), `PELModuli` (12,252 lines: moduli of polarized $\mathcal{O}$-abelian schemes, quasi-isogeny descent, Hodge bundle frames, ordinary étale point counts), `Uniformisation` (11,470 lines: `UnitaryPELSetting`, Hermitian symmetric domain charts, automorphy factors, adelic double-coset points), `IwahoriModels` (8,125 lines: assembly of Hecke correspondence maps and reduction to nearby-cycle vanishing `IwahoriModel.van`), `Correspondences` (7,431 lines: `HeckeCorrespondenceScheme`, ordinary/non-ordinary/basic/superspecial strata, Frobenius sections), `HeckeMaps` (6,919 lines), `ParahoricCells` (6,900 lines), `IwahoriLevel` (3,970 lines), `AutomorphyFactor` (3,645 lines), and `ExtremeCell` (2,753 lines).

**Main objects.**

- `IwahoriModel.IwahoriLevelModel₂.ITower M` (`ModuliSpaces.IwahoriModel.Defs:17`): a tower of flat, projective, reduced schemes $Z(J) \to \operatorname{Spec} \mathcal{O}_{k,(w)}$ indexed by open compact subgroups $J$ conjugate into $K$ in a division-algebra unitary similitude group $GU(B,*)$, integrally closed in their generic fibres, with finite transition morphisms $\tau(g, J', J)$ that are finite étale on the generic fibre and recover the smooth generic-fibre Shimura tower $T.S(J)$ by pullback. *Variant:* builds Iwahori integral models by finite normalization (`IsIntegrallyClosedInGenericFibre`) inside projective towers over $\operatorname{Spec} \mathcal{O}_{k,(w)}$ rather than Rapoport–Zink local models by formal-scheme gluing, tracking explicit torsion-flag determinants (`TorsionValuationDeterminantData`) on geometric points.
- `IwahoriModel.IsogenyCorrespondence.HeckeCorrespondenceScheme`, `NonOrdinaryStratum`, `BasicStratum`, `FrobeniusSectionData₂` (`ModuliSpaces.Correspondences.Statement:68`, `:174`–`:186`): proper correspondence schemes $c_1, c_2 : C \to S_X$ over DVR PEL models parametrizing level-compatible $\mathcal{O}$-quasi-isogenies of prescribed local type at a split prime $w$, Newton/Hasse-invariant strata on the special fibre, and radicial Frobenius sections in middle index $j = r$ over the ordinary locus. *Same* geometric setup as Harris–Taylor / Mantovan / Caraiani–Scholze PEL Hecke correspondences and Ekedahl–Oort/Newton strata.
- `IwahoriModel.SG.HodgeBundleFrameData` (`PELModuli.Statement:62`): Zariski-local bases of $\operatorname{Lie}(A/U)$ for universal PEL abelian schemes whose transition determinants equal the cocycle $\omega_{a,a'}$ of the determinant Hodge line bundle $\omega$ (used to construct Hasse invariants that cut out `NonOrdinaryStratum`).

**Main theorems.**

- `IwahoriModel.heckeCorrMapExists_holds : HeckeCorrMapExists`, `stepType_preserved_by_primeTo_hecke`, and `IwahoriModel.van` (`ModuliSpaces.IwahoriModels.Main:1749`–`:1755`): construct the prime-to-$\ell$ Hecke correspondence action on integral PEL towers, prove preservation of local parahoric/Iwahori step types under prime-to-$p$ Hecke operators, and deduce `UnitaryVanishing.Van` (vanishing of localized torsion cohomology outside middle degree) from the nearby-cycle inputs discharged in `T067`.
- `IwahoriModel.ModuliPoints.tangent_lower_bound_holds` and `LocDone.localIsogenyCalculus_holds` (`PELModuli.ObjectDescent:1265`, `ObjectsAtPoints:407`): dimension/tangent lower bounds and local quasi-isogeny cancellation on PEL moduli schemes.

**Uses and used by.** Imports `T039 Functoriality.SmallRank.ModuliSpaces` (157 edges), `T118 Functoriality.SmallRank.AbelianVarieties` (103), `T122 AbelianVarieties` (87), `T067 EtaleCohomology` (42), `T043 HeckeAlgebras` (35), `T104` (34), `T392 Adeles` (32), `T032` (18), `T181` (17), `T029` (14). Imported by `T122 AbelianVarieties` (81), `T067 EtaleCohomology` (11), `T043` (6), `T392` (5), `T225 Assembly` (2), `T029` (1).

**Results fed.** All 110 modules lie in the import closure of 20+ `Results.*` theorems (3,924 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T066 `Reciprocity.RegularWeight.HomologicalAlgebra` (120 files, 79,107 lines, 7,112 declarations)

**What it builds.** Provides the derived/cochain algebra behind change-of-weight patching, Borel–Serre boundary devissage, and torsion degree shifting for `Reciprocity.RegularWeight`. Its subfolders are `WeightedShifting` (15,282 lines) and `DegreeShifting` (3,321 lines: cup products with determinant and monomial group cocycles mod $p^k$ on Siegel parabolic unipotent radicals to shift torsion cohomology degrees across weights), `Towers` (9,088 lines) and `CochainTowers` (7,087 lines: inverse/ultraproduct towers of cochain complexes, multiplication cones, Wang exact sequences, and quasi-isomorphism invariance), `NormFunctor` (8,017 lines: multiplicative/norm induction of complexes across field extensions), `IntegralDuality` (7,057 lines) and `CompactSupports` (6,675 lines: Borel–Serre / Poincaré integral duality between cohomology and compactly supported cohomology via downward-closed face families), `PeriodicComplexes` (4,057 lines), `GroupCohomology` (3,634 lines), `LevelCochains` (3,185 lines), `Annihilators` (3,084 lines), `EquivariantCochains` (2,435 lines), `CohomologyBounds` (1,986 lines), `DirectSystems`, `FiniteType`, and `SiegelStratum`.

**Main objects.**

- `WeightedShifting.SiegelCrossedHomData`, `InteriorDegreeShiftSubmodule`, `cupWithCoordinateCochain`, `om0` (`WeightedShifting.Statement:241`, `:284`, `:947`, `:1319`): given a parabolic extension $1 \to \Gamma_u \to \Gamma_P \xrightarrow{\pi} \Gamma_M \to 1$ (the arithmetic Siegel parabolic unipotent radical $\Gamma_u$ over a Levi $\Gamma_M$) and a lattice representation mod $p^k$, constructs explicit top-degree determinant cocycles `om0` and monomial coordinate cocycles whose cup product shifts Levi cohomology classes on the boundary into interior cohomology of $\Gamma$ of a shifted highest weight (up to a controlled scalar loss `tLoss uI n` $= \prod_{a=1}^n (1 - u_I^a)$). *Variant:* completely explicit cocycle-level realization of Scholze's / Calegari–Geraghty's torsion degree-shifting argument on the Borel–Serre boundary.
- `Classicality.ComplexTower₂`, `HeckeMonoidDatum`, `PrimeToPFunctor` (`Towers.Defs:10`, `:233`, `:393`) and `IntegralDuality.InvariantDownwardFamily` (`EquivariantCochains.Defs:46`): towers of cochain complexes acted on by double-coset Hecke monoids $\Delta = K \backslash G / K$, and $\Gamma$-invariant downward-closed posets of Borel–Serre boundary faces computing compactly supported cohomology.

**Main theorems.**

- `Classicality.twLaw_holds : Classicality.T.TwLaw` (`HomologicalAlgebra.Towers.AdditiveMaps:389`): proves the master cochain-tower package — ultraproduct quasi-isomorphism invariance, multiplication-cone short exact and Wang sequences, and bounded torsion annihilation across tower limits.
- `WeightedShifting.TopCupProduct.cupInjT_of_topDegreeLerayHirsch` (`WeightedShifting.Statement:311`) and `MonomialCochainCocycle.dG_zres_mono_eq_zero` (`:1355`): prove cocycle closure of monomial coordinate cochains mod $p^k$ and injectivity of top-degree cup-product shifting on unipotent group cohomology via Leray–Hirsch.

**Uses and used by.** Imports `T029 AutomorphicForms` (83 edges), `T043 HeckeAlgebras` (43), `T134 Functoriality.SmallRank.HomologicalAlgebra` (40), `T033 Families` (34), `T279 Statements` (30), `T143 Algebra` (22), `T242` (18), `T001` (17), `T048` (13). Imported by `T029` (171), `T033` (101), `T043` (62), `T225 Assembly` (34), `T015` (22), `T022 ArtinConjecture.GaloisFields.Families` (9), `T279` (8).

**Results fed.** All 120 modules lie in the import closure of 20+ `Results.*` theorems (4,495 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T067 `Reciprocity.RegularWeight.EtaleCohomology` (100 files, 74,603 lines, 5,470 declarations)

**What it builds.** Proves Caraiani–Scholze generic middle-degree torsion vanishing for unitary PEL Shimura varieties (`NearbyCycles.vanishing : UnitaryVanishing.Van`) and builds the geometric nearby-cycle and modification-correspondence package behind the Iwahori Eichler–Shimura congruence relation (`EichlerShimura`). Its nine subfolders are `Correspondences` (17,813 lines: cohomological pullbacks, traces, and Lefschetz/Fitting calculus for correspondences), `NearbyCycles` (13,823 lines: nearby-cycle functors over trait valuation rings and specialization maps) and `NearbyCycleOperators` (8,241 lines: commuting correspondence operators on nearby cycles), `Modifications` (8,975 lines: blow-up/modification pullbacks on parahoric/Iwahori strata), `MiddleDegreeVanishing` (7,838 lines: Poincaré/functional symmetry and assembly of `UnitaryVanishing.Van`), `IwahoriCells` (5,907 lines: cell filtration of Iwahori special fibres), `EichlerShimura` (4,773 lines: `eichlerShimuraOperator`, cell filtrations, and Fitting-ideal annihilation of the Iwahori Eichler–Shimura polynomial), `UnitaryVanishing` (4,484 lines: weak Lefschetz, ordinary point counts, and complex-fibre comparisons), and `Specialisation` (2,749 lines).

**Main objects.**

- `EichlerShimuraIwahori.V.IwahoriSet w N`, `IwahoriDoubleCoset₂ w N j`, `IwahoriLevelModel`, `eichlerShimuraOperator` (`EtaleCohomology.EichlerShimura.Statement:15`–`:63`): the standard lower-mod-$\varpi$ Iwahori subgroup $I_w \le \mathrm{GL}_N(\mathcal{O}_w)$, the fundamental coweight double cosets $I_w \operatorname{diag}(1^{(j)}, \varpi^{-1\,(N-j)}) I_w$, an integral Iwahori-level model stratified by an `ExtremeCellSystem` over the closure valuation ring at $v \mid w$, and the operator polynomial $\sum_{j=0}^N (-1)^j q^{j(j-1)/2} U_{w,j} \operatorname{Frob}_v^{N-j}$ on $\ell$-adic tower cohomology. *Same* as classical Iwahori Hecke double cosets and the Blasius–Rogawski / Harris–Taylor / Wedhorn Iwahori Eichler–Shimura polynomial.
- `NearbyCycles.TraitValuation`, `IntegralModel₂`, `ModelCorrespondence` (`NearbyCycleOperators.ModelsAndPoints:7`–`:44`): integral models and correspondence diagrams over rank-$1$ trait valuation rings of $\overline{\mathbb{Q}}$ supporting specialization and nearby-cycle trace formulas with $\mathbb{Z}/p^k\mathbb{Z}$ coefficients.

**Main theorems.**

- `NearbyCycles.vanishing [IwahoriModel.Rank] : UnitaryVanishing.Van` (`EtaleCohomology.MiddleDegreeVanishing.Main:4`): unconditionally proves vanishing of torsion cohomology localized at a generic (non-Eisenstein) maximal Hecke ideal outside the middle degree for unitary PEL Shimura varieties, combining semiperversity / weak Lefschetz on Newton/Iwahori strata (`WeakLefschetz`), ordinary point counts, and Poincaré duality (`FunctionalSymmetry`).
- `EichlerShimuraIwahori.IwahoriGaloisCompatibility.Phi_gal` (`EichlerShimura.Statement:229`) and `ModificationMapPullback.refine` (`EichlerShimura.Modifications:25`): local Galois equivariance of the cell-to-tower cohomology map $\Phi$ and modification pullback compatibility for the Iwahori Eichler–Shimura relation.

**Uses and used by.** Imports `T032 Functoriality.SmallRank.EtaleCohomology` (333 edges), `T181 Functoriality.SmallRank.Schemes` (11), `T062 ModuliSpaces` (11), `T048 ForMathlib` (9), `T015` (6), `T104` (5), `T217 Schemes` (5), `T392 Adeles` (5). Imported by `T062 ModuliSpaces` (42), `T033 Families` (13), `T217` (7), `T029` (5), `T043` (5), `T015` (3), `T122` (3), `T225 Assembly` (1).

**Results fed.** All 100 modules lie in the import closure of 20+ `Results.*` theorems (3,796 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T122 `Reciprocity.RegularWeight.AbelianVarieties` (47 files, 32,136 lines, 2,128 declarations)

**What it builds.** Supplies the local and global abelian-scheme isogeny calculus at split places for the unitary PEL Shimura models in `T062`. Its six subfolders are `LocalTheory` (9,375 lines: $\mathcal{O}$-abelian schemes, split-place idempotent decompositions, local Hecke/Frobenius/Verschiebung isogeny types, ordinary CM points, and Hasse-matrix isogenies), `IsogenyChains` (8,380 lines: chains of cyclic/Iwahori flag isogenies and transversality criteria on special fibres), `MonogenicSubgroups` (5,245 lines: monogenic torsion subgroup schemes, primary parts, and marked points realized as polynomial roots), `IsogenyKernels` (3,985 lines: determinant criteria and specialization of finite flat isogeny kernels), `LevelStructures` (2,816 lines: prime-to-$\ell$ symplectic/Hermitian similarity level structures and bijectivity on torsion), and `HeckeIsogenies` (2,335 lines: uniformizer isogenies).

**Main objects.**

- `IwahoriModel.AbelianSchemeWithAction O R g`, `SplitPlaceIdempotents O W`, `IsIsogenyOfHeckeType w j c c' f`, `FrobeniusTwistData₃ n X X'` (`AbelianVarieties.LocalTheory.Defs:17`, `:29`, `:97`, `:102`): an abelian scheme $X/R$ of relative dimension $g$ with an action $i : \mathcal{O} \to \operatorname{End}(X)$ of a star-order $\mathcal{O}$; a family of idempotents $(e_w)_{w \in W}$ in $\mathcal{O}$ orthogonal and conjugate-permuted modulo a prime $\ell$; an $\mathcal{O}$-linear quasi-polarization-multiplying isogeny $f : X \to Y$ of multiplier $\ell^2$ whose $w$-primary and $c(w)$-primary kernel degrees are $\ell^{2r-j}$ and $\ell^{2r+j}$ and which agrees up to $\mathcal{O}_{(u)}^\times$ with multiplication by $\ell$ at all $u \notin \{w, c(w)\}$; and $n$-fold relative Frobenius/Verschiebung data $V \circ F = [\ell^n]_X$. *Same* mathematics as Harris--Taylor / Wedhorn local PEL isogeny types, written via order elements congruent to idempotents mod $\ell$ rather than $p$-divisible groups.
- `IwahoriModel.SG.Dat k`, `InfiniteLevelPoint D s`, `Lev D`, `NaiveModuliObject i T` (`AbelianVarieties.LocalTheory.Defs:115`, `:212`, `:220`, `:250`): integral PEL datum $(\mathcal{O}, *, V, \Lambda, \psi, G)$ over a number field $k$ with rank identity $r \cdot \operatorname{rk}_{\mathbb{Z}} \mathcal{O} = g$ and skew-Hermitian $\mathbb{Q}/\mathbb{Z}$-valued pairing $\psi$; geometric points equipped with Kottwitz Lie-algebra determinant/rank condition (`KottwitzCondition`) and full rational Tate marking $\eta : V \to X(\Omega)$ with kernel $\Lambda$ and Weil pairing compatibility; and finite-level moduli objects with theta-type polarization of degree $t^{2g}$ ($t \ge 4$), principal level $n \ge 3$, and auxiliary $m$-torsion points.
- `IwahoriModel.LocalIsogenyCalculus` (`LocalTheory.Defs:493`) and `IwahoriModel.GUa F` (`LocalTheory.ReductionSystems:222`): the ten-clause propositional interface bundling adjoint, place-divisibility, kernel-determination, base-change, quotient-existence, and zero-differential-Frobenius laws for $\mathcal{O}$-isogenies; and the finite-adelic even unitary similitude subgroup $\mathrm{GU}_{2r}(\mathbb{A}_F^\infty) \le \mathrm{GL}_{2r}(\mathbb{A}_F^\infty)$ with rational finite-adelic similitude factor $\nu \in (\mathbb{A}_{\mathbb{Q}}^\infty)^\times$.

**Main theorems.**

- Because `T122` and `T062` co-develop the namespace `IwahoriModel`, `T122` proves the concrete valuation, kernel-degree, Hasse-matrix, ordinary-CM, and isogeny-chain transversality theorems (`HasseMatrixIsogeny`, `OrdinaryCMPoints`, `Transversality`, `DeterminantKernelCriterion`, `KernelSpecialisation`, plus `DegreeOnePlaceValuation.v_le_one_nat` at `ReductionSystems:289`: $|n|_u \le 1$ on $E_u$), which `T062` assembles into `LocDone.localIsogenyCalculus_holds : LocalIsogenyCalculus` (`ModuliSpaces.PELModuli.ObjectsAtPoints:407`).

**Uses and used by.** Imports `T062 ModuliSpaces` (81 edges), `T118 Functoriality.SmallRank.AbelianVarieties` (45), `T039 Functoriality.SmallRank.ModuliSpaces` (32), `T043 HeckeAlgebras` (17), `T104` (11), `T048` (4), `T524 Valuations` (4). Imported by `T062 ModuliSpaces` (87), `T043 HeckeAlgebras` (8), `T344 Lattices` (2), `T067 EtaleCohomology` (2), `T217 Schemes` (1).

**Results fed.** All 47 modules lie in the import closure of 20+ `Results.*` theorems (1,343 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T135 `Reciprocity.RegularWeight.PadicGroups` (30 files, 26,693 lines, 2,377 declarations)

**What it builds.** Defines the universal local Langlands correspondence interface `LocalCorrespondence.*` used directly in the statements of `Challenge.lean` and `Results/Main.lean`, proves the dictionary between abstract local fields `LF` and concrete $p$-adic completions together with Weil--Deligne induction/restriction and Henniart $\varepsilon$-factor uniqueness properties, and develops Iwahori, pro-$p$ Iwahori, parahoric, Jacquet-module, and supercuspidal-type representation theory for $\mathrm{GL}_n(K)$. Its seven subfolders are `Iwahori` (8,091 lines: Iwahori--Matsumoto Hecke operators and unipotent-radical invariants), `LocalLanglands` (6,986 lines: `Statement`, `Models`, `FiniteExtensions`, `WeilDeligneComparison`, `InductionAndRestriction`, `HenniartEpsilonFactors`), `Parahorics` (4,184 lines: open parahorics and block Iwasawa decomposition), `ProPIwahori` (2,385 lines: pro-$p$ Iwahori generalized eigenspaces and parahoric radicals), `JacquetModules` (2,285 lines), `SupercuspidalTypes` (2,145 lines: Bushnell--Kutzko style supercuspidality criteria), and `ParahoricVectors` (617 lines).

**Main objects.**

- `LocalCorrespondence.LF`, `LF.W`, `WD x n`, `Irr x n` (`PadicGroups.LocalLanglands.Statement:6`, `:21`, `:40`, `:90`): a packaged non-archimedean place $x = (F, v)$ of a number field $F$ with completion $K = F_v$, algebraic closure $\overline{K}$, residue cardinality $q = \mathrm{N}(v)$, and Weil group $W_K \le \operatorname{Aut}_K(\overline{K}) \times \mathbb{Z}$ generated by lifts acting as $\zeta \mapsto \zeta^q$ on prime-to-$p$ roots of unity; Frobenius-semisimple $n$-dimensional complex Weil--Deligne representations $(\rho, N)$ satisfying $\rho(w) N = q^{\deg w} N \rho(w)$; and irreducible smooth complex representations $(\pi, V)$ of $\mathrm{GL}_n(K)$, with supercuspidality `Irr.SC` defined directly by vanishing of all proper block-unipotent coinvariants and genericity `Irr.Generic` defined via Whittaker models `Irr.Wh`. *Same* mathematical objects as Harris--Taylor / Henniart local Langlands for $\mathrm{GL}_n(K)$, packaged uniformly over all number-field completions so global theorems can quantify over `(a, \varepsilon, r)` satisfying `IsLocalLanglandsData a \varepsilon r`.
- `LocalCorrespondence.RankinSelbergIntegralLowerRank`, `RankinSelbergIntegralEqualRank`, `HasLocalLAndEpsilonFactors` (`LocalLanglands.Statement:150`--`:167`): JPSS local Rankin--Selberg zeta integrals in Iwasawa coordinates for $m < n$ and $m = n$, and the fractional-ideal characterization of local $L$- and $\varepsilon$-factors $e'(1-s) = \omega_\tau(-1)^{n-1} \varepsilon(s) e(s)$.
- `LocalCorrespondence.IsLocalLanglandsCorrespondence a \varepsilon r`, `IsLocalLanglandsData a \varepsilon r`, `LLC` (`LocalLanglands.Statement:176`, `:200`, `:215`): the full local Langlands axioms — bijection up to isomorphism, central character via local Artin map `IsArt a`, character twist, contragredient, JPSS local $L$- and $\varepsilon$-factor preservation for generic pairs, supercuspidality $\iff$ irreducibility, Zelevinsky segment (`IsSpecialTwist`) and Langlands quotient (`Antitone t`) compatibility — plus uniqueness, `HenniartUniqueness`, and field-isomorphism naturality `Natural`.

**Main theorems.**

- `LocalCorrespondence.Fin0.dw3 : WeilGroupIso` and `modelNonempty_holds : ModelNonempty` (`LocalLanglands.FiniteExtensions:451`--`:452`): establish the isomorphism between the Galois-closure Weil group `LF.W` of $x = (F,v)$ and the local Weil group model used in `Functoriality.SmallRank`, proving nonemptiness of local field models for every completion.
- `WeilDeligneDictionary.flat : Flat` and `WeilDeligneDictionary.pIso : LocalCorrespondence.WeilDeligneParameterBijection` (`LocalLanglands.WeilDeligneComparison:221`, `:228`): for every `x : LF` and `M : LocalFieldModel x`, transport $(\rho, N) \in \mathrm{WD}(x,n)$ bijectively up to isomorphism onto the model Weil--Deligne parameters $\mathrm{Par}(M.\mathrm{pt})$ preserving dimension, Frobenius-semisimplicity, trace characters, and norm.
- `WeilDeligneDictionary.Fin1.{parameterSpecialCompat_holds, parameterTemperedCompat_holds, pUnr, pLE, pEps, ovFact}` (`LocalLanglands.InductionAndRestriction:1820`--`:1826`): prove compatibility of the Weil--Deligne transport with special twists, temperedness, unramified parameters, local $L$- and $\varepsilon$-factors, and finite extensions. (The top theorem `LLC` itself is closed in `ArtinConjecture` / `Functoriality.Statements` by combining `T015`'s Bernstein--Zelevinsky reduction from supercuspidals with global reciprocity.)

**Uses and used by.** Imports `T038 Functoriality.SmallRank.PadicGroups` (43 edges), `T007` (20), `T001` (16), `T043 HeckeAlgebras` (15), `T029 AutomorphicForms` (13), `T132` (9), `T015 GaloisRepresentations` (9). Imported heavily across the library: `T035 Functoriality.Statements` (63), `T029` (32), `T078 ArtinConjecture.GaloisFields.PadicGroups` (24), `T033` (20), `T043` (20), `T015` (16), `T024`/`T063`/`T023` in `ArtinConjecture` (42), `T021 Results` (12), `T225 Assembly` (10).

**Results fed.** All 30 modules lie in the import closure of 20+ `Results.*` theorems (reaching 1,739--1,743 theorems across `Results`, including 289 in `shtuka_correspondence_theorem`); moreover `Results/Main.lean` directly imports and quantifies over `LocalCorrespondence.IsLocalLanglandsData`, `LF`, `WD`, `Irr`, and `Rec` in `local_langlands_theorem`, `ramanujan_selberg`, `riemann_hypothesis_standard_and_pairs`, `base_change_induction_strong_artin`, `purity_and_riemann_hypothesis`, `galois_to_automorphic`, `riemann_hypothesis_automorphic_and_sato_tate`, `automorphic_to_galois`, `artin_type_implies_artin`, `weights_zero_one_iff_abelian_varieties`, and `hasse_weil_smooth_proper`.

---

### T143 `Reciprocity.RegularWeight.Algebra` (43 files, 24,356 lines, 1,739 declarations)

**What it builds.** Provides the commutative-algebraic and ultraproduct-patching engine for Taylor--Wiles--Scholze and Calegari--Geraghty derived patching, together with the differential/Newton-chart algebra along deformation rings used to propagate automorphy across weight-change chains in `T015` and `T033`. Its seven subfolders are `CompleteLocalRings` (7,797 lines: depth, associated primes, Krull dimension of integral extensions, matrix ultralimits, and square-zero derivations), `Patching` (5,793 lines: `Ultrapatching` of minimal matrix complexes over power-series rings $\mathcal{O}_E[[X_1,\dots,X_h]]$, Artin--Rees for null-homotopy ideals, and depth lower bounds), `LiftingAlgebra` (4,118 lines: Schlessinger-type representability `Repr`, ultralimit quotients `ULimEx`, point height vs.\ quotient Krull dimension `HtPt`/`FibDim`, and path lifting `LiftingAlongPath` via approximate idempotent charts), `Polynomials` (2,834 lines: pseudo-division, Newton identities, resultants, discriminants), `CommutativeRings` (2,403 lines: universal resultants and coherence of valuation/Noetherian rings), `PowerSeriesVariables` (1,250 lines), and `Ultraproducts` (161 lines: Łoś limits).

**Main objects.**

- `FramedDeformation.OPt A`, `Link \varpi c N J xb y y'`, `Chain \varpi c N J d xb`, `QuasiProjectiveRepresenting \Lambda S \beta G` (`Algebra.LiftingAlgebra.Defs:11`, `:26`, `:33`, `:42`): $\mathcal{O}_E$-points $A \to \mathcal{O}_E$ of a complete Noetherian local $\mathcal{O}_E$-algebra $A$; congruence links mod $\varpi^c$ between pairs of $\mathcal{O}_E$-points on $R_0 \times A$ witnessed through an integral-domain complete local test algebra $B$ of characteristic $0$ with relative tangent dimension $\le d$; and a bounded-rank quasi-projective generator bound up to scalar annihilation by $\beta \in \Lambda$ on a functor of derivations or Selmer classes over finite local PIRs $\Lambda'$. *New:* replaces smoothness of local lifting rings by explicit $\varpi^b$-scaled approximate idempotent Jacobian charts `UltralimitQuotients.Cht` (`LiftingAlgebra.Defs:264`) and an $\mathcal{O}_E$-adic Newton fixed-point lemma (`Newton`, `:311`) so minimal primes $\mathfrak{q} \subseteq R$ of Krull dimension $\ge d + G + 1$ propagate across congruent links (`T.LiftingAlongPath`, `:47`).
- `NormFunctor.Tower E h D U H s`, `diamondEliminationIdeal \delta P`, `IwahoriPowerSubgroup v m M` (`Algebra.Patching.Ultrapatching:27`, `:151`, `:278`): an ultrafilter-indexed sequence of bounded cochain complexes $C_n$ of $H_n$-modules whose terms are free over $\mathcal{O}_E[[X_1,\dots,X_h]]/\mathfrak{m}^{\kappa_n}$ ($\kappa_n \to \infty$ along $\mathcal{U}$) with bounded mod-$\mathfrak{m}$ cohomology cardinalities vanishing above degree $D$; the ideal generated by $\delta_l - 1 - P_l$ eliminating Taylor--Wiles diamond units; and the $M$-th power diagonal subgroup inside the local Iwahori subgroup $I_v \le \mathrm{GL}_m(F_v)$. *Variant:* performs Calegari--Geraghty derived patching directly on finite-rank graded matrices `SquareMatrix₉ N (PS E h)` via matrix ultralimits (`IsMatrixUltralimit`, `:420`) rather than derived categories of pseudocompact modules.

**Main theorems.**

- `NormFunctor.C.automorphy_of_patching_nakayama` (`Patching.Ultrapatching:363`), together with `operatorsModHomotopyFiniteArtinRees_holds` (`:786`), `integralTorsionOccurrence_holds` (`:790`), and `BinomialDivisibilityUnipotence.unip` (`:825`): given an ultralimit minimal matrix complex over $S_\infty = \mathcal{O}_E[[X_1,\dots,X_h]]$ acted on up to homotopy by $\prod_n H_n$, proves that the quotient by the null-homotopic operator ideal $\mathfrak{A}$ is a finite $S_\infty$-module satisfying Artin--Rees, relates mod-$(X,\mathfrak{m}^r)$ torsion cohomology annihilation to characteristic-$0$ augmentation annihilation up to a uniform power $\ell^e$, and deduces prime-ideal support of Krull dimension $\ge h - d_0 + 1$ when cohomology is supported in $[a, a + d_0]$.
- `FramedDeformation.htPt_holds : T.HtPt` and `FramedDeformation.fibDim_holds : T.FibDim` (`Algebra.LiftingAlgebra.PointHeight:68`, `:75`): for any prime $\mathfrak{q} \subseteq \ker y$ of a complete Noetherian local $\mathcal{O}_E$-algebra $A$ at a $Q_\ell$-point $y$, $\operatorname{dim}(A/\mathfrak{q}) \ge D + 1 \iff \operatorname{ht}(\ker y / \mathfrak{q}) \ge D$, yielding fibre-dimension transfer across domain morphisms $R \to \Omega$.
- `IntegralDuality.cohV : ValuationNoetherianCoherent` (`CommutativeRings.CoherentRings:260`): every valuation domain $\Lambda$ and every Noetherian commutative ring $\Lambda$ is coherent (`Coh \Lambda`), supplying finiteness of presentation for torsion/valuation Borel--Serre cochains in `T066` and `T225`.

**Uses and used by.** Imports `T007 Functoriality.SmallRank.GaloisRepresentations` (24 edges), `T192 Functoriality.SmallRank.Algebra` (19), `T279 Statements` (12), `T043` (9), `T033` (7), `T015` (7), `T066` (5). Imported by `T015 GaloisRepresentations` (55), `T033 Families` (55), `T029 AutomorphicForms` (28), `T043 HeckeAlgebras` (26), `T066 HomologicalAlgebra` (22), `T225 Assembly` (5).

**Results fed.** All 43 modules lie in the import closure of 20+ `Results.*` theorems (1,182 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T164 `Reciprocity.RegularWeight.LinearAlgebra` (32 files, 20,029 lines, 1,704 declarations)

**What it builds.** Supplies two linear-algebraic toolkits for `Reciprocity.RegularWeight`: (1) Iwahori $LU$ factorizations, positive-root unipotent coordinate spaces, and minor-monomial lattices defining the finite-rank classical algebraic subspaces inside overconvergent/distribution modules for change-of-weight in `T033`, and (2) ultrametric matrix perturbation, Jordan block/symmetric-power dimension calculus, Kolchin unipotent flags, and skew-Hermitian determinant identities used in Galois-representation and automorphic cohomology arguments (`T015`, `T027`, `T029`). Its six subfolders are `Matrices` (9,792 lines: `UltrametricPerturbation`, `TriangularModMaximalIdeal`, `EigenvaluesOfPowers`, `Transvections`, `NilpotentSkew`, `KolchinFlag`, `UnitriangularElimination`, `SkewHermitianDeterminant`), `JordanTypes` (4,147 lines: Jordan partitions, eigenspace dimensions, symmetric-power products), `LUDecomposition` (2,964 lines: `LeadingMinors`, `IwahoriLocalRing`, `Integrality`), `Minors` (2,124 lines: `TensorPowers`, `OrthogonalIdempotentBasis`, `JordanBases`), `Hermitian` (811 lines), and `Congruences` (191 lines).

**Main objects.**

- `ChangeOfWeight.IwahoriLUDecomposition.IsUni`, `UnipotentCoordinates.Pt L s S`, `ptAct`, `lowB` (`LUDecomposition.LeadingMinors:12`; `IwahoriLocalRing:669`, `:685`, `:688`): upper unitriangular matrices $U \in M_m(R)$; the local Iwahori coordinate space $\mathrm{Cos}(L,s) \times (S \to \Phi_m^+ \to \mathcal{O})$ pairing depth-$s$ cosets with positive-root coordinates over a finite set $S$ of embeddings of $L$ above $p$; and the right-lower-triangular Iwahori-torus monoid action $\iota_e(\gamma) M(p,e) = M(\gamma \cdot p, e) B_{\mathrm{low}}(\gamma, p, e)$. *Variant:* explicit coordinate-free-of-rigid-geometry model of the Iwahori Bruhat cell $N^+ B^-$ used to build $p$-adic distribution modules in `T033`.
- `ChangeOfWeight.MinorMonomialLattice.minorMonomial`, `LoCm.clFn`, `LoCm.classicalSpace lam s S` (`LUDecomposition.Integrality:256`, `:591`, `:595`): products of principal minor determinants of integral point matrices raised to dominant weight differences $w_{\mathrm{mult}}(\lambda_e)$, spanning the finitely generated $\mathcal{O}$-submodule `classicalSpace` of algebraic highest-weight polynomial functions on `Pt L s S`. *Same* mathematical representation as Borel--Weil algebraic induction on the Iwahori cell inside locally analytic/distribution induction.

**Main theorems.**

- `ChangeOfWeight.UnipotentCoordinates.monoid_action_lower_cocycle` (`LUDecomposition.IwahoriLocalRing:991`): proves that `ptAct` is a monoid action of `L.IwahoriTorusMonoid` on `Pt L s S` and that `lowB` satisfies the regular lower-triangular matrix and diagonal cocycle identities $B_{\mathrm{low}}(\gamma \gamma', p) = B_{\mathrm{low}}(\gamma, \gamma' \cdot p) B_{\mathrm{low}}(\gamma', p)$ with diagonal entries dividing powers of $\tau_e(\varpi_p)$.
- `ChangeOfWeight.LoCm.classicalSpace_fg` and `pointMatrixIntegral_uni` (`LUDecomposition.Integrality:583`, `:598`): verify integrality of unitriangular point matrices and finite generation of the algebraic minor-monomial subspace `classicalSpace lam s S` over $\mathcal{O}$.

**Uses and used by.** Imports `T015 GaloisRepresentations` (23 edges), `T007` (16), `T001` (7), `T054` (5), `T033` (4), `T207` (4). Imported by `T015 GaloisRepresentations` (52), `T033 Families` (24), `T027 PadicHodgeTheory` (14), `T029 AutomorphicForms` (6), `T294 EllipticCurves` (5), `T228` (4), `T043` (4), `T135` (3), `T066` (3).

**Results fed.** All 32 modules lie in the import closure of 20+ `Results.*` theorems (1,258 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T200 `Reciprocity.RegularWeight.Analysis` (16 files, 15,635 lines, 1,416 declarations)

**What it builds.** Provides both archimedean complex-analytic bounds on Hermitian symmetric domains of quasi-split unitary groups $\mathrm{U}(r,r)$ (cusp boundary sequences, majorant norms, Schwarz-lemma monodromy bounds, and bounded holomorphic limits used to control sections at cusps in `T029` and `T217`) and $p$-adic power-series analysis (complete local $p$-adic exponential/logarithm on $p^2 A$ and Mahler/binomial decay interpolation for `T027` and `T033`). Its three subfolders are `HermitianMatrices` (7,983 lines: `MatrixInequalities`, `HermitianProjector`, `BoundedHolomorphicLimits`), `PowerSeries` (5,398 lines: `AdicExponential`, `DecayInterpolation`), and `BinomialWeights` (2,254 lines: `LeftInverseOverPID`, `SeriesEvaluation`).

**Main objects.**

- `UnitaryCusps.Sfm A`, `InfiniteFrame F`, `IsUni`, `IsNeg`, `IsStandardBoundarySequence` (`Analysis.HermitianMatrices.MatrixInequalities:408`--`:420`, `:464`): the split $2r \times 2r$ Hermitian form $S = \begin{psmallmatrix} 0 & I_r \\ I_r & 0 \end{psmallmatrix}$ on `BlockIndex₅ = Fin r ⊕ Fin r`; families $Z = (Z_w)_{w \mid \infty}$ of $2r \times r$ complex frames over the infinite places of a CM field $F$ satisfying the negative-definiteness condition $-(Z_w^* S Z_w) > 0$ (parametrizing the tube domain $\mathcal{D}_{r,r}$ for the quasi-split unitary group `IsUni`); and standard sequences $(\zeta_m)$ in the Siegel-type tube domain whose upper-left $(c+1) \times (c+1)$ imaginary part diverges to $+\infty$ while remaining bounded off the boundary block. *Same* as classical tube-domain coordinates and Satake/Baily--Borel boundary sequences for $\mathrm{U}(r,r)$.
- `PeriodModule.CompleteLocalExpLog p` (`PadicHodgeTheory.TangentBound.Statements:611`, proved in `Analysis.PowerSeries.AdicExponential:620`): for every complete Noetherian local $\mathcal{O}_E$-algebra $A$ over a finite extension $E/\mathbb{Q}_p$, an exponential map $\operatorname{ex} : A \to A$ satisfying $\operatorname{ex}(a+b) = \operatorname{ex}(a)\operatorname{ex}(b)$ on $p^2 A$, $\operatorname{ex}(a) - 1 \in p^2 A \cap \mathfrak{m}_A^K$ whenever $a \in p^2 A \cap \mathfrak{m}_A^K$, power-series Taylor expansion $l!\, s_l = x(a)^l$ under every $\mathbb{Q}_p$-specialization $x$, chain rule $D(\operatorname{ex}(a)) = x(\operatorname{ex}(a)) D(a)$ for bounded derivations $D$, and surjectivity onto $1 + p^2 A$.

**Main theorems.**

- `PeriodModule.adic_exponential (p : ℕ) [Fact p.Prime] : CompleteLocalExpLog p` (`Analysis.PowerSeries.AdicExponential:620`): constructs and verifies the complete local $p$-adic exponential and logarithm on $p^2 A$ (note $p^2$ handles $p = 2$ and odd $p$ uniformly without case-splitting on $p > 2$), used in `T027` to linearize crystalline-box tangent bounds on complete local deformation rings.
- `UnitaryCusps.MonodromySchwarzBound` and `BoundedHolomorphicLimits` (`HermitianMatrices.HermitianProjector:578`, `BoundedHolomorphicLimits`): prove majorant positivity and rapid decay of cusp-vanishing holomorphic sections along `IsStandardBoundarySequence`s toward boundary strata of $\mathrm{U}(r,r)$ locally symmetric varieties.

**Uses and used by.** Imports `T033 Families` (12 edges), `T029 AutomorphicForms` (8), `T392 Adeles` (4), `T048` (4), `T344 Lattices` (4), `T001` (4), `T435 RigidGeometry` (3). Imported by `T029 AutomorphicForms` (13), `T033 Families` (12), `T348 RealGroups` (4), `T344 Lattices` (4), `T407 Heights` (3), `T225 Assembly` (2), `T217 Schemes` (2), `T066` (2), `T027` (2).

**Results fed.** All 16 modules lie in the import closure of 20+ `Results.*` theorems (1,000 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T215 `Reciprocity.RegularWeight.RepresentationTheory` (22 files, 14,261 lines, 1,131 declarations)

**What it builds.** Develops algebraic and finite-dimensional representation theory of $\mathrm{GL}_n$, $\mathrm{GL}_2$, and compact/real unitary groups needed across automorphic cohomology (`T029`), Galois tensor-product irreducibility (`T015`), and torsion weight shifting (`T066`). Its six subfolders are `InvariantForms` (4,131 lines: bilinear/Hermitian forms on isotypic sums, tensor-product irreducibility with big-image fillers, and truncated-exponential Kronecker characteristic polynomials), `HighestWeight` (3,548 lines: `AdjointCompatibility`, `UnitaryTrick`, `Factorisation`, `PolynomialDecomposition`), `Branching` (3,529 lines: `ReductionAndFlags`, `IdempotentLifting`, `BlockLevels`), `Semisimple` (1,156 lines: `BlockSums`, `CharacterSplitting`), `GL2Weights` (1,122 lines: Weyl character formula for $\mathrm{GL}_2$), and `Weights` (775 lines).

**Main objects.**

- `AutomorphicCohomology.HighestWeightReduction.HighestWeightModel n` and `RationalRepDecomposition₂.IsRationalProductRep` (`HighestWeight.AdjointCompatibility:451`, `:758`): an antitone dominant weight $a : \operatorname{Fin} n \to \mathbb{Z}$ together with an algebraic highest-weight representation $\xi : \mathrm{GL}_n(\mathbb{C}) \to \mathrm{GL}_e(\mathbb{C})$, and tensor decompositions across infinite places of rational algebraic representations of restriction-of-scalars groups. *Same* as classical Cartan--Weyl highest-weight representations of $\mathrm{GL}_n$.
- `DeRhamReciprocity.BlockTriangularFiltration.FiltrationRefinement.{LevelZeroOrthogonal, refinedLevel}` (`InvariantForms.FormsOnIsotypicSums:134`, `:149`): orthogonal refinements of invariant bilinear/Hermitian forms on block-triangular Galois subquotients.

**Main theorems.**

- `AutomorphicCohomology.KroneckerCoefficientDerivative.exD` and `lieD` (`HighestWeight.UnitaryTrick:290`, `:313`) and `AlgebraicSchurLemma.alg_cmp` (`AdjointCompatibility:193`): establish $\mathbb{R}$-linear Lie-algebra differentiation of twisted Kronecker products $\xi \otimes \overline{\xi'} \otimes |\det|^{-s}$ and Weyl's unitary trick connecting compact $\mathrm{U}(n)$ irreducibility/invariants to algebraic $\mathrm{GL}_n(\mathbb{C})$ coefficient systems in `T029`.
- `DeRhamReciprocity.FillerTensorIrreducibility.irreducible_generic_of_irrH` (`InvariantForms.TensorProductIrreducibility:72`) and `KroneckerCharpolyDeterminant.charpoly_kronecker_congr` (`InvariantForms.TruncatedExponential:339`): deduce generic $Q_p$-irreducibility and cyclotomic-tower irreducibility of tensor products $X \otimes A$ with a big-adjoint-image representation $A$ when $\dim X + 1 < \dim A$, and prove invariance of $(S \otimes_K A).\mathrm{charpoly}$ depending only on $A.\mathrm{charpoly}$.

**Uses and used by.** Imports `T029 AutomorphicForms` (21 edges), `T001` (11), `T015 GaloisRepresentations` (11), `T043` (7), `T007` (6), `T143` (4), `T027` (4), `T135` (4). Imported by `T029 AutomorphicForms` (15), `T015 GaloisRepresentations` (15), `T043 HeckeAlgebras` (5), `T066 HomologicalAlgebra` (5), `T027` (2), `T021 Results` (1).

**Results fed.** All 22 modules lie in the import closure of 20+ `Results.*` theorems (895 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T217 `Reciprocity.RegularWeight.Schemes` (17 files, 14,214 lines, 818 declarations)

**What it builds.** Proves three scheme-theoretic pillars behind the integral Iwahori Shimura models of `T062` and the Caraiani--Scholze nearby-cycle vanishing theorem of `T067`: (1) existence of flat projective integral normalization towers of unitary PEL Shimura varieties (`NormalisationTower`), (2) spreading out of analytically adapted Hasse-type cusp-vanishing sections to prove affineness/fibre-compactification and perversity/cohomological vanishing on finite étale covers of the ordinary locus (`OrdinaryLocusCover`), and (3) smooth/étale torsion-free pro-étale test charts for nearby cycles (`SmoothSchemes`). Its three subfolders are `OrdinaryLocusCover` (6,058 lines), `NormalisationTower` (5,507 lines), and `SmoothSchemes` (2,649 lines).

**Main objects.**

- `UnitaryCusps.CoverCompatibleWithCorrespondence`, `VanPush`, `MainCov` (`Schemes.OrdinaryLocusCover.Defs:18`, `:154`, `:160`): compatibility of a finite étale cover $\pi_0 : Y \to U_0$ of the nonvanishing locus $U_0 = X_{s \neq 0}$ of a power of the Hodge bundle $\omega^{\otimes m}$ with a family of Hecke correspondences; Artin-type vanishing of $H^b_{\text{ét}}(Z, j_{!} \pi_{0*} \Lambda) = 0$ in degrees $b < \dim \mathcal{D}_F$ for torsion fields $\Lambda$ of characteristic $\ell$; and the spreading-out statement `MainCov` from complex tube-domain uniformization `Unif F fC \omega b` over a finitely generated subring $R \subset \mathbb{C}$ to almost all reductions $\operatorname{Spec} \kappa$. *Variant:* bypasses toroidal/minimal Baily--Borel compactification schemes of PEL Shimura varieties at Iwahori level by constructing enough cusp-vanishing sections `existsAdaptedSeries_holds` on the complex analytic uniformization so that $U_0 = Z_{s \neq 0}$ is affine (`IsFibreCompactification`) and $j_! \pi_{0*} \Lambda$ satisfies lower-degree vanishing directly!
- `NearbyCycles.PieceWithProEtaleTest` (`SmoothSchemes.TorsionFreeChart:314`): local modification charts over trait valuation rings isolating smooth/torsion-free strata for nearby-cycle specialization in `T067`.

**Main theorems.**

- `UnitaryCusps.NormalisationTower.integralTower_exists : IwahoriModel.IwahoriLevelModel₂.IntegralTowerExists` (`Schemes.NormalisationTower.GenericEtaleness:1028`): constructs the integral normalization tower `ITower` of flat projective reduced schemes over $\operatorname{Spec} \mathcal{O}_{k,(w)}$ from generic-fibre Shimura towers by finite integral-closure quotients and generic étaleness (`quotEt`).
- `UnitaryCusps.coreC : CoreC`, `mainAbs : MainAbs`, and `siegAll` (`Schemes.OrdinaryLocusCover.Main:1456`, `:1462`, `:1469`): combine complex cusp-arc decay (`cuspFormArcDecay_holds`) and base-point-free adapted automorphic series (`existsAdaptedSeries_holds`, `seriesFamilyNoCommonZero_holds`) with `UniformisedCompactification.spreadAll` to prove `MainCov` and Siegel-set coverage for quasi-split unitary groups over unramified CM fields.

**Uses and used by.** Imports `T032 Functoriality.SmallRank.EtaleCohomology` (23 edges), `T039 Functoriality.SmallRank.ModuliSpaces` (11), `T181 Functoriality.SmallRank.Schemes` (11), `T067 EtaleCohomology` (7), `T029 AutomorphicForms` (6), `T013 AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes` (4), `T344` (3), `T348` (3), `T200 Analysis` (2). Imported by `T062 ModuliSpaces` (7), `T067 EtaleCohomology` (5), `T029 AutomorphicForms` (1).

**Results fed.** All 17 modules lie in the import closure of 20+ `Results.*` theorems (627 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T228 `Reciprocity.RegularWeight.NumberFields` (26 files, 13,136 lines, 913 declarations)

**What it builds.** Proves the CM-field, cyclic Grunwald--Wang tower, Chebotarev split-prime, and local congruence-unit theorems required throughout `Reciprocity.RegularWeight` to pass to benign CM base extensions where places above $p$ or $\ell$ split with prescribed local degrees and disjointness from Galois avoidance fields. Its three subfolders are `CMFields` (6,940 lines: `ChineseRemainderElement`, `Compositum`, `ConjugatePrimes`, `DegreeOneFrobenius`, `GaloisCompositum`, `PlacesUnderEmbeddings`, `PrimeRepresentatives`, `BiquadraticExtension`, `UnramifiedCMField`), `CyclicTowers` (3,560 lines: `GrunwaldWangStep`, `PrimesOfGivenOrder`, `InertStepIwahoriBaseChange`, `ResidueBoundSplitField`), and `Places` (2,636 lines: `CongruenceUnits`, `ComplexConjugation`, `CMAndTotallyReal`, `SplitEmbeddings`, `LocalDecomposition`, `QuadraticExtensions`).

**Main objects.**

- `PhiModuleTheory.WeightedKernelStatements.opK` and `IsKernelOfWeight` (`NumberFields.Places.CongruenceUnits:750`, `:755`): Hecke/group-algebra operators on patched $S_\infty = \mathcal{O}_E[[X_1,X_2]]$ quotients twisting a prime-to-$v_0$ Hecke operator $r \in \Delta$ by the local algebraic weight representation `D.LocalWeightRep` at $v_0$.
- `RegularReciprocity.RestrictedParameterSupport.FrobUp` (`Places.CMAndTotallyReal:390`) and `WeightedShifting.OtherPlaceAboveP.placeUnderEmbedding₃` (`CMFields.PlacesUnderEmbeddings:87`): Frobenius lifts and embedding-to-place assignments above $p$ in CM composita.

**Main theorems.**

- `DeRhamReciprocity.fdUp_holds : FdUp` (`CMFields.BiquadraticExtension:122`): for any CM field $F$ and finite Galois avoidance extension $X/F$, constructs a solvable CM chain $F \subseteq \dots \subseteq K$ into a `Fd K` CM field linearly disjoint from $X$ over $F$.
- `WeightedShifting.goodOf_holds : GoodOf` (`Places.SplitEmbeddings:315`) and `AutomorphicCohomology.splitC_ne` (`CMFields.ConjugatePlaces:132`): prove that every prime $w \mid \ell$ in a CM field $E$ in which $\ell$ splits completely satisfies $\bar{w} \neq w$, and deduce the large-CM-field and `NonPolarizableAndCovers.IsGoodField` hypotheses (distinctness of conjugate places, split quadratic imaginary base $E_0$, and local degree $\ge 2m$ above $\ell$) from `AdmissibleFieldData`.
- `DeRhamReciprocity.W.auxiliaryTowerImplication_holds` (`CyclicTowers.ResidueBoundSplitField:124`): constructs cyclic soluble CM towers achieving arbitrarily large residue degree bounds at primes above $p$ while preserving local Iwahori base-change solvability (`InertStepIwahoriBaseChange`, `GrunwaldWangStep`).

**Uses and used by.** Imports `T007 Functoriality.SmallRank.GaloisRepresentations` (53 edges), `T207 Functoriality.SmallRank.NumberFields` (20), `T015 GaloisRepresentations` (19), `T001` (16), `T029` (11), `T132` (11). Imported by `T015 GaloisRepresentations` (40), `T029 AutomorphicForms` (18), `T225 Assembly` (12), `T043 HeckeAlgebras` (11), `T066 HomologicalAlgebra` (7), `T033 Families` (7).

**Results fed.** All 26 modules lie in the import closure of 20+ `Results.*` theorems (749 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T241 `Reciprocity.RegularWeight.GaloisCohomology` (16 files, 12,463 lines, 903 declarations)

**What it builds.** Proves the mod-$\ell^N$ Poitou--Tate / Greenberg--Wiles Selmer duality theorem and the Chebotarev existence of Taylor--Wiles primes for non-polarized (full $\mathrm{GL}_m \times \mathrm{GL}_1$, rather than unitary/polarized) torsion Galois modules over CM fields (`PoitouTate`, `GreenbergWiles`), together with central-extension and local framed-lifting ring existence (`CentralExtensions`). Its three subfolders are `CentralExtensions` (4,695 lines: `GaloisFixedElement`, `Realisation`), `PoitouTate` (4,247 lines: `CohomologyModPrimePower`, `DualModulePairing`, `Main`), and `GreenbergWiles` (3,521 lines: `LocalExistence`, `Approximation`, `ComplexCriterion`).

**Main objects.**

- `FramedDeformation.TaylorWilesPrimes q`, `TameGen p F P \tau`, `GlobalLiftingData l E m` (`PoitouTate.CohomologyModPrimePower:11`, `:17`, `:169`): a $q$-tuple of primes $P_i$ of $\overline{\mathbb{Z}}$ with Frobenius lifts $\varphi_i$ and tame inertia generators $\tau_i \in I_{P_i} \cap G_F$ generating every $p$-power smooth quotient of tame inertia; and the global framed deformation datum (polarized or unpolarized flag `pol : Prop`, number fields $F \subseteq L$, ramification set $T$, complex conjugations, residual/lift representations into `BlockMatrix₃ m`, and base local ring $(R_0, J)$). *Variant:* works directly with $\mathbb{Z}/\ell^N\mathbb{Z}$- or finite-ring $\Lambda$-valued torsion adjoint Galois modules `IsUnramifiedTorsionGaloisModule p N F a \varepsilon T c` (rather than mod-$\varpi$ residual fields alone), bounding the Selmer functor up to a controlled scalar loss $(2\beta)^6$ via `QuasiProjectiveRepresenting` so non-self-dual Calegari--Geraghty / Taylor--Wiles--Scholze patching works integrally mod $\varpi^N$ when residual representations have non-scalar centralizers or reducible mod-$\varpi$ reductions.

**Main theorems.**

- `FramedDeformation.poitouTateModPrimePow_holds : T.PoitouTateModPrimePow` (`PoitouTate.Main:100`): for an unramified mod-$p^N$ torsion Galois module $a : G_F \to M_\omega(\Lambda)$ with dual-Selmer annihilation witness `DualKill F a \varepsilon T Q e \beta` at Taylor--Wiles primes $Q$, proves that `SelmerFunctor F a T c Q e` is `QuasiProjectiveRepresenting` over $\Lambda$ with scalar loss $(2\beta)^6$ and generator bound $|\omega| + q k$.
- `FramedDeformation.existsTaylorWilesPrimes_holds : T.ExistsTaylorWilesPrimes` (`PoitouTate.Main:85`) and `tameEx_holds : T.TameEx` (`DualModulePairing:1318`): prove existence of tame inertia generators at all primes $P \nmid p$ and construct sequences $(Q_n)_{n \ge 0}$ of $q$-tuples of Taylor--Wiles primes at level $N + n$ killing the dual Selmer group up to $(2\beta)^3$ while prescribing Frobenius images in $\operatorname{Gal}(\overline{\mathbb{Q}}/M \cdot K_n)$.
- `FramedDeformation.locEx_holds : T.LocEx` (`GreenbergWiles.LocalExistence:576`): proves representability of the completed product of local framed lifting rings across places above $p$ and $T$ using `T143`'s `repr_holds`.

**Uses and used by.** Imports `T213 Functoriality.SmallRank.GaloisCohomology` (14 edges), `T007` (11), `T132` (9), `T207` (6), `T015 GaloisRepresentations` (5), `T143 Algebra` (2). Imported by `T015 GaloisRepresentations` (31), `T043 HeckeAlgebras` (4), `T279 Statements` (3), `T033` (1), `T029` (1), `T228` (1), `T027` (1).

**Results fed.** All 16 modules lie in the import closure of 20+ `Results.*` theorems (622 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T249 `Reciprocity.RegularWeight.ClassFieldTheory` (23 files, 11,823 lines, 941 declarations)

**What it builds.** Constructs CM ray class fields, principal split primes with prescribed local congruence conditions (`PrincipalSplitPrimeExists`, used to construct auxiliary Hecke operators and eliminate central/unit obstructions in `T029`, `T033`, `T043`), and algebraic Hecke / CM twisting characters (`AlgebraicCharacters`, `TwistingCharacter`). Its three subfolders are `RayClassCharacters` (5,938 lines: `Statements`, `UnitRankSurjection`, `ScalarMatrices`, `SplitPlacesChebotarev`, `Surjectivity`, `DeepLevel`), `AlgebraicCharacters` (2,954 lines: `LocalCharacters`, `TowerAscent`), and `TwistingCharacter` (2,931 lines: `CMNormExistence`, `RayClassCharacter`).

**Main objects.**

- `Classicality.IsPrincipalWithDivisor T e x d \gamma`, `T.RayClassFieldExists`, `T.PrincipalSplitPrimeExists` (`RayClassCharacters.Statements:24`, `:51`, `:158`): an element $\gamma \in L^\times$ of a CM field $L$ congruent to prescribed local units $x_v$ modulo $\varpi_v^{e_v}$ at $v \in T$ and having exact valuation divisor $d$ outside $T$; existence of ray class extensions `IsRay T e N` for arbitrary modulus $(T, e)$ over a CM field $L$; and existence of split degree-$1$ primes $w \neq \bar{w}$ outside avoidance sets $Z$ that are both Frobenius witnesses in prescribed Galois cosets and generated by a single principal element $(\gamma) = w$ satisfying simultaneous local congruences mod $\varpi_v^{e_v}$ on $T$.
- `Classicality.T.ForallGLData` and `T.GeneralLinearCohomologyBounds` (`RayClassCharacters.Statements:402`, `:411`): the universal quantifier over global $\mathrm{GL}_m(\mathbb{A}_L)$ Taylor--Wiles cochain packages and the Borel--Serre cohomological dimension bound $D = [L^+ : \mathbb{Q}] m^2 - 1$ (notice $|\mathrm{CP}(L)| \cdot m^2 - 1 = \frac{1}{2}[L:\mathbb{Q}] m^2 - 1$, matching $\dim_{\mathbb{R}}(\mathrm{GL}_m(\mathbb{C})^{|\mathrm{CP}(L)|} / (\mathrm{U}(m)^{|\mathrm{CP}(L)|} \cdot \mathbb{R}_{>0}))$).

**Main theorems.**

- `Classicality.UnitTorsionInputs.{rayF, unitTors, intPt, curve}` (`RayClassCharacters.SplitPlacesChebotarev:237`--`:240`): unconditionally prove `T.RayClassFieldExists` over CM fields along with the unit-torsion quotient finiteness inputs, feeding `PrincipalSplitPrimeExists`.
- `TwistingCharacter.{CMNormExistence, RayClassCharacter}` and `AlgebraicCharacters.LocalCharacters` (`semisimple_of_irreducible₆` at `:305`): construct algebraic Hecke characters on CM fields with prescribed infinity-type conjugation behavior and local norm transfers to twist Galois representations into conjugate-self-dual or prescribed-central-character normalizations.

**Uses and used by.** Imports `T007 Functoriality.SmallRank.GaloisRepresentations` (34 edges), `T029 AutomorphicForms` (16), `T015 GaloisRepresentations` (14), `T132 Functoriality.SmallRank.ClassFieldTheory` (14), `T001` (10), `T033 Families` (10). Imported by `T015 GaloisRepresentations` (27), `T029 AutomorphicForms` (20), `T043 HeckeAlgebras` (13), `T033 Families` (12), `T225 Assembly` (9).

**Results fed.** All 23 modules lie in the import closure of 20+ `Results.*` theorems (702 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T294 `Reciprocity.RegularWeight.EllipticCurves` (16 files, 8,884 lines, 604 declarations)

**What it builds.** Constructs automorphic $2$-dimensional Galois blocks `RankTwoBlockWithMonodromy` from elliptic curves over number fields $M$ with controlled multiplicative reduction (nontrivial monodromy $N \neq 0$) at a prescribed Galois-stable finite set of places $U$ (including places above $p$ via Tate-curve / Kummer $p$-adic Hodge theory), and proves joint Zariski-density dichotomies for families of $\mathrm{GL}_2$ blocks and plane-cubic point counts (`MonodromyOverP`, `CMBase`). These rank-$2$ blocks serve as the tensor/direct-sum building blocks in `T015` and `T225` to probe and match nontrivial monodromy operators $N \neq 0$ at $v \mid p$ in `SemistableCompatibility`. Its two subfolders are `MonodromyOverP` (4,867 lines: `Statements`, `LocalPairs`, `Main`, `PolarisedBlocks`) and `CMBase` (4,017 lines: `PlaneCubicPointCounts`, `BoundedMatrixGroups`, `HodgeTateWeights`, `CurveExistence`).

**Main objects.**

- `SemistableCompatibility.I.RankTwoBlockWithMonodromy \iota M U a b Y \pi` and `T.EllipticBlockGeneral` (`EllipticCurves.MonodromyOverP.Statements:50`, `:197`): a $2$-dimensional $\mathcal{O}_{\ell}$-valued Galois representation $Y$ attached to a cuspidal automorphic representation $\pi$ of $\mathrm{GL}_2(\mathbb{A}_M)$ of Hodge--Tate weights $\{a, b\}$, with big adjoint image, pure of weight $1$ away from $p$, de Rham at $p$, Weil--Deligne pure of weight $1$ at all $P \mid p$, crystalline with $N = 0$ at $P \mid p$ outside $U$ (where $\pi_P$ is spherical), and having infinite inertia / nontrivial local monodromy (`NZp M P Y`) precisely at $P \in U$. `EllipticBlockGeneral` asserts existence of such an $(E, \pi)$ of weights $\{0,1\}$ for every `Fd M` and Galois-stable finite place set $U$ containing at least one prime $P \nmid p$, constructed by weak approximation of Weierstrass coefficients (`IsMultiplicativeOrdinaryCurve`). *Same* geometric idea as Harris--Taylor / Taylor--Yoshida probing of local monodromy via tensoring with multiplicative-reduction elliptic curves.

**Main theorems.**

- `SemistableCompatibility.I.kummerExtensionSemistable_holds : T.KummerExtensionSemistable`, `mulZpC : T.TateCurveMonodromyLargeJ`, and `ellipticBlockGeneral_of_galM` (`MonodromyOverP.Main:1017`--`:1019`; plus `blkSOf_holds` in `PolarisedBlocks:8`): unconditionally prove semistability and Hodge--Tate weights $\{0,1\}$ of upper-triangular Kummer $2 \times 2$ extensions $\begin{psmallmatrix} 1 & * \\ 0 & \varepsilon_p^{-1} \end{psmallmatrix}$ and Tate-curve local monodromy at $v \mid p$ when $|j(E)|_v > 1$, and deduce `T.EllipticBlockGeneral` from `W0.GaloisRepOfForms False` (discharged in `T225`).
- `DeRhamReciprocity.jd0 : JointDensityDichotomy`, `sharedTransferHypotheses_holds : SharedTransferHypotheses`, and `JointDensityFamily.isJointlyZariskiDense_conjugates` (`CMBase.BoundedMatrixGroups:1227`, `:1233`; `PlaneCubicPointCounts:390`): prove Goursat/Lie-algebra joint Zariski density of pairwise non-twist-equivalent big-image $\mathrm{GL}_2$ representations across Galois conjugates, discharging `SharedTransferHypotheses` for `T015` and `T225`.

**Uses and used by.** Imports `T015 GaloisRepresentations` (51 edges), `T027 PadicHodgeTheory` (24), `T061 Functoriality.SmallRank.EllipticCurves` (16), `T054` (13), `T029` (8), `T164` (5), `T225` (4). Imported by `T015 GaloisRepresentations` (30), `T027 PadicHodgeTheory` (4), `T225 Assembly` (2), `T029` (1), `T033` (1), `T228` (1), `T170 ArtinConjecture.AllFieldsProofs.AdelicLevels` (1).

**Results fed.** All 16 modules lie in the import closure of 20+ `Results.*` theorems (443 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---
### T344 `Reciprocity.RegularWeight.Lattices` (7 files, 5,791 lines, 431 declarations)

**What it builds.** Proves geometry-of-numbers, Witt isotropic cusp-subspace, and lattice-basis adaptation theorems supporting both the analytic cusp-vanishing section engine on quasi-split unitary Shimura varieties (`T200`, `T217`, `T029`) and PID lattice-stabilizer algebra for crystalline deformation boxes (`T027`). Its three subfolders are `GeometryOfNumbers` (3,977 lines: `ShortVectorsTheorem`, `MinkowskiIntegerVectors`, `LocalisedLattice`), `Flags` (1,049 lines: `FlagAdaptedLatticeBasis`), and `IntegralStructures` (765 lines: `LatticesOverPID`, `HighestWeightLattices`).

**Main objects.**

- `UnitaryCusps.BaseVarietyData F` and `AdaptedSituation x c` (`Lattices.GeometryOfNumbers.LocalisedLattice:539`, `:570`): a smooth quasi-compact separated model $f : X \to \operatorname{Spec} R$ over a subring $R \subset \mathbb{C}$ whose complex fibre $X_{\mathbb{C}}$ carries a tube-domain uniformization `Unif F fC \omega b` and a family of automorphic sections $(s_i, \varphi_i)$, paired with a Hecke correspondence base-change diagram acting on the second projection via a cusp Levi translation `cuspLeviElement g one T`.
- `UnitaryCusps.MajorantFreeAction.matrixRealQuadForm₂` (`ShortVectorsTheorem:301`): the total positive-definite real quadratic majorant $\sum_{w \mid \infty} \operatorname{Re}(v_w^* M(Z_w) v_w)$ on $\mathcal{O}_F$-lattices inside $F^{2r}$.

**Main theorems.**

- `UnitaryCusps.free_and_properly_discontinuous` (`ShortVectorsTheorem:990`), `wittIsotropicSubspaceIsCusp_holds` (`LocalisedLattice:502`), and `SeriesNonvanishing.klingenUniqueLargestTerm_holds` (`MinkowskiIntegerVectors:1256`): prove via positive-definite majorants that neat congruence subgroups $\Gamma \le \mathrm{U}(r,r)(F)$ act freely and properly discontinuously on the negative-frame tube domain, that every maximal totally isotropic $F$-subspace is $\mathrm{U}(r,r)(F)$-conjugate to the standard cusp subspace, and that Klingen/Poincaré-type automorphic series possess a unique strictly dominant Fourier/Minkowski term along standard boundary sequences (guaranteeing nonvanishing away from the target cusp).
- `FramedDeformation.CrystallineBox.LatticeBasisArtinRees.stab` (`IntegralStructures.LatticesOverPID:43`): matrix conjugation representation $M X = X M'$ for operators preserving column-spanned submodules over commutative rings/PIDs.

**Uses and used by.** Imports `T029 AutomorphicForms` (8 edges), `T048` (4), `T200 Analysis` (4), `T043` (2), `T122` (2), `T001` (2). Imported by `T029` (8), `T062 ModuliSpaces` (4), `T200` (4), `T122` (3), `T217 Schemes` (3), `T027` (2), `T225 Assembly` (1).

**Results fed.** 6 of 7 modules lie in the import closure of 20+ `Results.*` theorems (317 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T348 `Reciprocity.RegularWeight.RealGroups` (9 files, 5,556 lines, 427 declarations)

**What it builds.** Supplies the archimedean Lie-group and symmetric-space inputs at complex places of CM fields (`ComplexPlace`, 1,995 lines) for $\mathrm{GL}_N(\mathbb{C})$ harmonic differential forms and Casimir eigenvalues (`T029`, `ArtinConjecture`), together with holomorphic tube-domain coordinate charts and Petersson strip-growth bounds on $\mathrm{U}(r,r)$ (`UnitaryDomain`, 3,561 lines).

**Main objects.**

- `AutomorphicCohomology.ComplexPlaceStatements.IsTensorCoefficientSystem \xi \xi' s c`, `HasTorusWeight`, `CasimirEigenvalue₃` (`RealGroups.ComplexPlace.MatrixCoefficients:17`--`:35`): algebraic coefficient systems $|\det g|^{-s} (\xi(g) \otimes \xi'(\bar{g}))$ on the symmetric space of $\mathrm{GL}_N(\mathbb{C})$, compact-torus weights on $\bigwedge^\bullet \mathfrak{p}^* \otimes V$, and the Casimir eigenvalue match $2 \sum_i (k_i/2)^2 + 2 \sum_i (-k_i/2)^2$ on principal-series $K$-finite matrix coefficients. *Same* as Borel--Wallach / Clozel cohomological parameters for $\mathrm{GL}_N(\mathbb{C})$.
- `UnitaryCusps.FrameCoordinateChange.matrixTauCoord` and `AdelicSiegelSets.zetaPt` (`UnitaryDomain.FrameCoordinates:20`, `BorelElements:14`): affine Siegel upper-half-space coordinates $\tau = X Y^{-1}$ on the negative-frame domain $\mathcal{D}_{r,r}$ (`neg_std_iff`: $-(Z^* S Z) > 0 \iff -(\zeta + \zeta^*) > 0$) and Borel Iwasawa basepoint translates.

**Main theorems.**

- `AutomorphicCohomology.LaplacianCasimirEntries.casimir_entry_of_harmonic` (`ComplexPlace.MatrixCoefficients:402`) and `AutomorphicCohomology.wtN_holds : WtN` (`HarmonicModule:418`): Kuga's formula equating the Hodge Laplacian $d d^* + d^* d = 0$ on harmonic invariant cochains to scalar Casimir action $\Omega \cdot x = c_{\mathrm{cas}} x$, and the Clozel infinity-type / cohomological-degree constraint (`InfinityTypeDegree`) pinning the archimedean Langlands parameter of a cohomological representation of $\mathrm{GL}_N(\mathbb{C})$.
- `UnitaryCusps.growth_of_monodromy` (`UnitaryDomain.AxisLineCharts:427`): deduces Petersson polynomial/Fourier strip-decay bounds `PGrowS F` along unipotent cusp arcs from `DiscMonodromyDichotomy`.

**Uses and used by.** Imports `T029 AutomorphicForms` (14 edges), `T042 Functoriality.SmallRank.RealGroups` (12), `T039` (10), `T017` (6), `T001` (4), `T200 Analysis` (4). Imported by `T029` (12), `T062 ModuliSpaces` (5), `T024 ArtinConjecture.GaloisFields.AutomorphicForms` (5), `T217 Schemes` (3), `ArtinConjecture` topics `T290`/`T180`/`T087`/`T063`/`T098` (5).

**Results fed.** All 9 modules lie in the import closure of 20+ `Results.*` theorems (318 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T392 `Reciprocity.RegularWeight.Adeles` (7 files, 3,717 lines, 382 declarations)

**What it builds.** Sets up the global and finite-adelic quasi-split even unitary group $\mathrm{U}(r,r)$ over a CM field $E$, its Siegel parabolic subgroup, its split-place local isomorphisms $\mathrm{GL}_{2r}(E_w) \hookrightarrow \mathrm{U}(r,r)(\mathbb{A}_E^\infty)$, Landherr's Hasse-principle splitting theorem for Hermitian forms over unramified CM extensions, and finite-index congruence stabilizer properties (`Adeles.UnitaryGroup`).

**Main objects.**

- `IwahoriModel.Rank` (`Adeles.UnitaryGroup.Rank:3`): the global positive half-rank typeclass `(r : ℕ, pos : 0 < r)` parameterizing $\mathrm{U}(r,r)$ and $\mathrm{GL}_{2r}$ across `T062`, `T067`, `T122`, `T029`, `T043`.
- `IwahoriModel.VH.UUq E`, `UUa E`, `siegel A`, `IsLocalUnitaryEmbedding w j` (`Adeles.UnitaryGroup.Defs:14`--`:30`): rational and finite-adelic points of the split even unitary group $\mathrm{U}(r,r)$, its block-upper-triangular Siegel parabolic $\{g \mid g_{21} = 0\}$ (whose Levi is $\mathrm{GL}_r(E)$, hosting $\mathrm{GL}_r$ torsion classes on the Borel--Serre boundary!), and the canonical local factor embedding $\mathrm{GL}_{2r}(E_w) \to \mathrm{U}(r,r)(\mathbb{A}_E^\infty)$ at a split place $w \neq \bar{w}$ trivial outside $\{w, \bar{w}\}$.

**Main theorems.**

- `IwahoriModel.VC.localUnitaryEmbedding_exists : VH.LocalUnitaryEmbeddingUnique` (`UnitaryGroup.FixedPoints:138`): unique existence of the split-place embedding $\mathrm{GL}_{2r}(E_w) \hookrightarrow \mathrm{U}(r,r)(\mathbb{A}_E^\infty)$ for every $w \neq \bar{w}$.
- `IwahoriModel.landherrSplitUnitary₂ : LandherrSplitUnitary` (`MatrixInvolution:271`) and `arith_stabiliser_at_level` (`IntegralAdelesLattice:1282`): prove Landherr's local-global splitting criterion identifying an unramified-CM PEL unitary group with the quasi-split group $\mathrm{U}(r,r)$ when signatures and local invariants match, and verify neatness/arithmeticity `UnitaryCusps.Arith` of congruence stabilizers for principal level $n \ge 4r + 10$.

**Uses and used by.** Imports `T001` (5 edges), `T062 ModuliSpaces` (5), `T104` (3). Imported by `T062 ModuliSpaces` (32), `T029 AutomorphicForms` (9), `T043 HeckeAlgebras` (7), `T067 EtaleCohomology` (5), `T200 Analysis` (4).

**Results fed.** All 7 modules lie in the import closure of 20+ `Results.*` theorems (152 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T407 `Reciprocity.RegularWeight.Heights` (4 files, 3,355 lines, 340 declarations)

**What it builds.** Constructs positive-definite Hermitian symmetric-space cells, archimedean Lattice/Hadamard height functions, torsion-freeness of congruence subgroups, and weak-approximation $S$-projections for $\mathrm{GL}_N(E)$ and $\mathrm{U}(r,r)(E)$ over a CM field $E$ (`Heights.UnitaryReduction`: `CellsAndHeights`, `HadamardInequality`, `HeightInvariance`, `MajorantBlocks`), feeding Borel--Serre reduction theory in `T066`, `T029`, and `ArtinConjecture`.

**Main objects.**

- `UnitaryCusps.UnitarySymmetricSpace₂.PosDefHermitianCell E N` and `archimedeanHeight Q v` (`Heights.UnitaryReduction.CellsAndHeights:26`, `:36`): tuples $Q = (Q_w)_{w \in \mathrm{CP}(E)}$ of $N \times N$ positive-definite Hermitian matrices with $\prod_w \det(Q_w) = 1$ (parametrizing $\prod_{w \mid \infty} \mathrm{GL}_N(\mathbb{C})/\mathrm{U}(N)$ modulo real determinant scaling) acted on by `(g⁻¹)* Q g⁻¹`, and the multiplicative archimedean norm height $\prod_{w \in \mathrm{CP}(E)} v_w^* Q_w v_w$ for $v \in E^N$.

**Main theorems.**

- `UnitaryCusps.UnitarySymmetricSpace₂.{partGL, congruenceTorsionFree_holds₃, unitarySPartExists_holds₂}` (`MajorantBlocks:552`, `:553`, `:1036`): establish Borel--Serre reduction cells and torsion-freeness of sufficiently deep congruence subgroups for $\mathrm{GL}_N(E)$, and prove weak approximation / $S$-component projection for $\mathrm{U}(r,r)(\mathbb{A}_E^\infty)$ at conjugate-stable finite place sets $S$.

**Uses and used by.** Imports `T001` (5 edges), `T042` (3), `T200` (3), `T279` (2), `T116` (2), `T469` (2). Imported by `T066 HomologicalAlgebra` (7), `T029 AutomorphicForms` (4), `T015` (2), `ArtinConjecture` topics `T098`/`T504`/`T024` (3), `T043` (1).

**Results fed.** All 4 modules lie in the import closure of 20+ `Results.*` theorems (262 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T415 `Reciprocity.RegularWeight.FieldTheory` (3 files, 3,091 lines, 246 declarations)

**What it builds.** Proves three auxiliary field-theoretic and $p$-adic analytic results (`FieldTheory.AuxiliaryFields`): (1) existence of abstract field isomorphisms $\overline{\mathbb{Q}_p} \simeq \mathbb{C}$ together with Clifford-theoretic persistence of infinite-image irreducibility `IrrInf` under Galois induction of regular-weight de Rham representations (`PadicComplexIsomorphism`), (2) first-order Taylor moment estimates on $\mathbb{C}_p$ for Tate-curve Jacobi theta series (`TateCurveTheta` inside `PadicComplexIsomorphism`, 2,377 lines, feeding `T294`), and (3) imaginary-quadratic compositum and soluble-chain monomial/trace character nonvanishing lemmas (`ImaginaryQuadraticCompositum`, `SolubleChainField`).

**Main objects & theorems.**

- `DeRhamReciprocity.N.PadicComplexIso.io (p : ℕ) [Fact p.Prime] : Nonempty (PadicAlgCl p ≃+* ℂ)` (`PadicComplexIsomorphism:42`): proves $|\overline{\mathbb{Q}_p}| = 2^{\aleph_0} = |\mathbb{C}|$ and deduces $\overline{\mathbb{Q}_p} \simeq \mathbb{C}$ via Steinitz classification of algebraically closed fields of characteristic $0$.
- `DeRhamReciprocity.N.InducedRepProperties.InducedIrreducibleInfinite.irrInf` (`PadicComplexIsomorphism:215`): if $V = \operatorname{Ind}_{G_M}^{G_L} Z$ is induced from an irreducible infinite-image de Rham representation $Z$ over $M$ whose conjugate Hodge--Tate weight multiset $\sum_i \nu(j \circ x_i)$ is multiplicity-free (`Nodup`) at some embedding $j$, then $V$ remains irreducible on every open subgroup of $G_L$ (`IrrInf L V`).
- `DeRhamReciprocity.TateCurveTheta.ThetaMomentBound.thetaSeriesFirstOrder_holds` (`PadicComplexIsomorphism:2369`): uniform $\mathbb{C}_p$-ultrametric linear-approximation bounds for Tate-curve theta moments used to compute Kummer/Tate-curve periods in `T294`.

**Uses and used by.** Imports `T001` (6 edges), `T007` (4), `T048` (1), `T015` (1), `T164` (1). Imported by `T015 GaloisRepresentations` (4), `T294 EllipticCurves` (1), `T164 LinearAlgebra` (1), `T029 AutomorphicForms` (1).

**Results fed.** All 3 modules lie in the import closure of 20+ `Results.*` theorems (206 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T435 `Reciprocity.RegularWeight.RigidGeometry` (12 files, 2,473 lines, 251 declarations)

**What it builds.** Develops a lightweight, purely algebraic theory of Tate algebras of restricted multivariate power series $A\langle X_1,\dots,X_n \rangle$ over $I$-adically complete rings $(A, I)$, their evaluation homomorphisms on closed polydiscs, Jacobian/minor partial derivatives, formal polydisc de Rham complexes, and the formal Poincaré lemma and identity theorem (`RigidGeometry.TateSeries`). This replaces general rigid-analytic spaces in `T033` when comparing locally analytic/overconvergent distribution complexes on Iwahori polydiscs with finite-rank classical algebraic representations via the BGG/de Rham resolution.

**Main objects.**

- `ChangeOfWeight.TateRestrictedSeries.IsNull I g`, `IsRes I f`, `RestrictedSeriesSubalgebra I \iota`, `evF I f a` (`RigidGeometry.TateSeries.NullFamilies:7`, `RestrictedSeries:10`, `:43`, `Evaluation:12`): families $g : J \to A$ tending to $0$ $I$-adically ($\{j \mid g(j) \notin I^k\}$ finite for all $k$), the Tate subalgebra $A\langle X_i \rangle_{i \in \iota} \subseteq A[[X_i]]$ of restricted power series, and convergent $I$-adic evaluation $f(a) = \sum_{\alpha} c_\alpha a^\alpha$. *Same* ring as classical Tate algebras over adic rings, built directly over `Mathlib.RingTheory.MvPowerSeries` without Huber/adic-space sheaves.
- `ChangeOfWeight.NullFamilyForms.FormCoefficients \iota A` and `deRhamDifferential₂` (`PolydiscDifferentialForms:27`, `:35`): formal exterior differential forms $\sum_{|K|=q} f_K(X)\, dX_K$ with restricted-series coefficients on a polydisc and their exterior derivative $d$.

**Main theorems.**

- `ChangeOfWeight.TateRestrictedSeries.eq_zero_of_restricted_eval_eq_zero` (`TateSeries.IdentityTheorem:9`): if $A$ is an $I$-adically complete integral domain and $f \in A\langle X_1,\dots,X_n \rangle$ vanishes on $P^n$ for a subset $P \subseteq A$ containing nonzero elements in every $I^k$, then $f = 0$.
- `ChangeOfWeight.NullFamilyForms` formal Poincaré lemma (`TateSeries.PoincareLemma`): exactness of `deRhamDifferential₂` on restricted-series differential forms over a polydisc in characteristic $0$ (up to controlled $p$-adic denominators from integration $(j_i + 1)^{-1}$), feeding finite-slope classicality `zMid_thm` in `T033`.

**Uses and used by.** Imports `Mathlib` power-series/adic-completion modules, `T048` (2), `T033` (1), `T143` (1). Imported by `T033 Families` (20 edges), `T200 Analysis` (3), `T043` (1), `T279` (1), `T143` (1).

**Results fed.** All 12 modules lie in the import closure of 20+ `Results.*` theorems (161 theorems reached uniformly across the main reciprocity and $L$-function `Results`).

---

### T442 `Reciprocity.RegularWeight.TraceFormula` (2 files, 2,218 lines, 120 declarations)

**What it builds.** Proves local-trace and endoscopic sign-swap cancellation lemmas at an Iwahori place (`TraceFormula.IwahoriPlace`: `EndoscopicSigns` and `LocalTraces`) for definite/quasi-split unitary base change, isolating the $n+1$-dimensional Frobenius characteristic polynomial from an $(n+2)$-dimensional endoscopic isobaric sum $\pi \boxplus \chi$ once the auxiliary $1$-dimensional character $\chi$ is spherical.

**Main theorems.**

- `EichlerShimuraIwahori.iwahoriEigenvalueImplication_holds : IwahoriCharpolyStatements.IwahoriEigenvalueImplication` (`TraceFormula.IwahoriPlace.LocalTraces:1244`): deduces the Iwahori Frobenius-eigenvalue inclusion at a split place $u \neq \bar{u}$ by choosing a CM division-algebra frame with two negative archimedean places (`frameTwoNegativePlaces₂`) and matching endoscopic central signs (`eps_swap`).
- `EichlerShimuraIwahori.FrobeniusCharpolyIsobaricSum.cPol_HP_of_spherical` (`LocalTraces:1435`): cancels the degree-$1$ spherical Hecke polynomial factor $X - q_w^{1/2} \mu_w(\varpi_w)^{-1} \alpha_\chi$ from the Frobenius characteristic polynomial of $(r_j \otimes \nu) \oplus (c' \otimes \nu^{n+1})$ to recover `HasCharpolyAtPrime` for $r_j$.

**Uses and used by.** Imports `T007` (3), `T015` (3), `T001` (1), `T029` (1), `T038` (1). Imported solely by `T015 GaloisRepresentations` (3 edges).

**Results fed.** Both modules lie in the import closure of 20+ `Results.*` theorems (95 theorems reached uniformly).

---

### T468 `Reciprocity.RegularWeight.GroupTheory` (3 files, 1,658 lines, 142 declarations)

**What it builds.** Proves character-division, Newton power-sum multiset uniqueness, and ultraproduct Frobenius trace-separation lemmas (`GroupTheory.Characters.{Division, SeparatePoints}`, `CentralSubgroups.FiniteIndexPreimage`) used in `T015`, `T029`, and `T225` to peel off twisting characters when extracting Galois traces from Scholze/torsion virtual traces.

**Main objects & theorems.**

- `WeightedShifting.traceEqOfEqOffCharacterKernel_holds : TraceEqOfEqOffCharacterKernel` (`GroupTheory.Characters.Division:461`; def `:14`): over an algebraically closed field $K$ of characteristic $0$, if two semisimple matrix representations $A \in \mathrm{Rep}_a(\Gamma, K)$ and $B \in \mathrm{Rep}_b(\Gamma, K)$ satisfy $\operatorname{tr} A(g) = \operatorname{tr} B(g)$ for all $g \in \Gamma$ with $\psi(g) \neq 1$, where $\psi : \Gamma \to K^\times$ satisfies $\psi^e \neq 1$ for $1 \le e \le (a+b)^2$, then $\operatorname{tr} A(g) = \operatorname{tr} B(g)$ for *all* $g \in \Gamma$.
- `WeightedShifting.multisetEqOfPowerSumsEq_holds : MultisetEqOfPowerSumsEq` (`Characters.Division:463`; def `:18`): two multisets $s, t$ of nonzero elements of a characteristic-$0$ field $K$ with equal $m$-th power sums for $1 \le m \le |s| + |t|$ are equal.
- `IntegralDuality.PowerSumNonvanishing.pw` (`Characters.SeparatePoints:982`): separates Satake eigenvalue multisets in the ultraproduct algebraic closure $\prod_{\mathcal{U}} \overline{\mathbb{Q}_p}$ from three-term twisted trace identities `TwistedTraceThreeTermRelation`.

**Uses and used by.** Imports `T007` (2), `T015` (2), and `Mathlib`. Imported by `T015` (5), `T029` (3), `T066` (2), `T215` (2), `T225` (1), `T249` (1), `T043` (1), `T279` (1).

**Results fed.** All 3 modules lie in the import closure of 20+ `Results.*` theorems (97 theorems reached uniformly).

---

### T503 `Reciprocity.RegularWeight.LocalFields` (1 file, 904 lines, 55 declarations)

**What it builds.** A single utility module `LocalFields.Units.PrincipalUnits` proving quantitative Hensel polynomial-splitting lemmas (`PolynomialSplittingHensel.split`), ultrametric eigenvalue root-separation margins avoiding multiplicative cyclic sets $e_0^{\mathbb{Z}}$ (`RootSeparationMargin.margin`, `PowerNearOne.pow_near_core`), and profinite-module scalar restriction (`ModuleScalarRestriction.restrictScalarsAlong`) for `T033`, `T015`, and `T228`.

**Main theorems.**

- `FramedDeformation.PolynomialSplittingHensel.split` (`PrincipalUnits:788`): if $f \in \mathcal{O}_E[X]$ is monic of degree $m$ and approximates $\prod_{j=1}^m (X - t_j)$ in value and derivative at $d$-separated nodes $t_i \in \mathcal{O}_E$ to within $\varepsilon < \min(d^{2(m-1)}, d^{m-1})$, then $f$ splits completely over $\mathcal{O}_E$ into distinct linear factors.
- `FramedDeformation.RootSeparationMargin.margin` (`PrincipalUnits:565`): continuity of root-ratio regular-Steinberg / Taylor--Wiles non-degeneracy conditions ($\alpha_a \neq q^e \alpha_b$ for $|e| \le B$) under small coefficient perturbations over normed algebraically closed fields.

**Uses and used by.** Imports `Mathlib`, `T048`, `T033`, `T007`. Imported by `T033 Families` (3 edges), `T015 GaloisRepresentations` (2), `T228 NumberFields` (1).

**Results fed.** Its module lies in the import closure of 20+ `Results.*` theorems (45 theorems reached uniformly).

---

### T524 `Reciprocity.RegularWeight.Valuations` (1 file, 614 lines, 65 declarations)

**What it builds.** A single algebraic utility module `Valuations.Determinants.DeterminantValuation` providing additive divisibility-valuation comparison on products (`DeterminantValuationKernel`), $p$-torsion cardinality bounds for $p$-divisible subgroups under quasi-inverses $\psi \circ f = [p^2]$ (`PrimePowerTorsionCount.cnt_le`), universal trivial-square-zero local extensions $A \oplus A^m$ (`SquareZeroUniversalAlgebra`), and nilpotence exponent bounds $t^{\dim_\kappa B} = 0$ on finite-dimensional local $\kappa$-algebras (`DerivationVanishingRank.pow_rank`), feeding `T122` and `T062`.

**Main theorems.**

- `UnitaryVanishing.PrimePowerTorsionCount.cnt_le` (`DeterminantValuation:238`): if $P \le G$ and $Q \le H$ are $p$-divisible additive subgroups and $f : G \to H$, $\psi : H \to G$ satisfy $f(P) \subseteq Q$ and $\psi(f(x)) = p^2 x$, then $|P[p]| \le |Q[p]|$ (proved by comparing $|P[p^k]| = |P[p]|^k \le |Q[p^{k+2}]| = |Q[p]|^{k+2}$ as $k \to \infty$).
- `UnitaryVanishing.DerivationVanishingRank.pow_rank` (`DeterminantValuation:497`): every $t \in \mathfrak{m}_B$ in a finite-dimensional local $\kappa$-algebra $B$ satisfies $t^{\dim_\kappa B} = 0$.

**Uses and used by.** Imports only `Mathlib`. Imported by `T122 AbelianVarieties` (4 edges) and `T062 ModuliSpaces` (1).

**Results fed.** Its module lies in the import closure of 20+ `Results.*` theorems (40 theorems reached uniformly).

---
## Folder `AutomorphicForms` (107 topics, 7,759 files, 674,592 lines)

### Architecture of `AutomorphicForms`

`AutomorphicForms` (7,759 files, 674,592 lines across 107 topics) constructs the analytic, adelic, local-harmonic, converse-theorem, Rankin--Selberg, Godement--Jacquet, Langlands-group, and Sato--Tate theory of cuspidal and isobaric automorphic representations of $\mathrm{GL}_n(\mathbb{A}_K)$ over $\mathbb{Q}$ and arbitrary number fields $K$, together with two companion packages (`UnramifiedPlaces` and `EigenvalueOneQuarter`). Its 107 topics fall into two structural layers:

1. **Six core topics (7,253 files, 642,741 lines = 95.3% of the folder):**
   - `T360 AutomorphicForms.GeneralLinear.EveryPlace` (7 files, 4,991 lines): defines the foundational adelic cusp-form namespace `RamanujanSelberg.*` (`Ad`, `Pl`, `G`, `IsCuspForm`, `Sat`, `HasInfinitesimalCharacter`, `Form`, `RealIsobaricSum`, `Form.Tempered`) used across the entire library and `Results/Main.lean`, and proves `GeneralLinearForms.main` bridging the unramified Ramanujan bound (`GaussianModel.Ramanujan`) to temperedness, multiplicity one, Laplace eigenvalue bounds, and functoriality implications at every place.
   - `T004 AutomorphicForms.GeneralLinear.Proofs` (4,884 files, 392,730 lines): the main analytic proof engine across 95 subpackages — Godement--Jacquet standard $L$-functions (`GodementJacquet`, `LocalZetaFunction`, `MatrixZetaIntegrals`), JPSS and archimedean Rankin--Selberg theory (`RankinSelbergIntegrals`, `ArchimedeanRankinSelberg`, `ArchimedeanWhittakerIntegrals`, `JacquetFunctionals`), archimedean Capelli/Harish-Chandra/converse theory (`ArchimedeanModels`, `ArchimedeanConverse`, `ArchimedeanParameters`, `GammaMultiplicativity`), Eisenstein series and converse theorems (`EisensteinSums`, `ConverseTheoremPreliminaries`), Iwahori/spherical vectors (`IwahoriForms`, `SphericalVectors`), reduction theory, and Selberg-class membership.
   - `T325 AutomorphicForms.GeneralLinear.Assembly` (103 files, 6,671 lines): assembles the global Langlands-group axioms (`Frame` over $\mathbb{Q}$ and `Frame4` over number fields $K$, embedding $W_{\mathbb{R}} \hookrightarrow \mathcal{L}_K$), Dirichlet-mean inner-product calculus (`Mns`, `Was`, `WaP`, `SystemClassClosureAndUniqueness`), Gaussian-field and soluble-tower weak transfers, and archimedean/Artin matching (`endInf`).
   - `T020 AutomorphicForms.GeneralLinear.NumberFields` (1,953 files, 202,559 lines): upgrades cusp forms to Hilbert-space and $(\mathfrak{g}, K_\infty)$-module cuspidal and isobaric representations (`CuspidalRep K`, `Isobaric K`) over every number field $K$, proving local-component admissibility and Godement--Jacquet $L$/$\varepsilon$-factors, newform/oldform dimension formulas, Borel--Jacquet equivalence, circle-method and Steinberg/supercuspidal converse theorems, full compact-group functorial lifts (`Lifts K`), base change, automorphic induction, tensor induction, Asai lifts, Mackey cuspidality criteria, Grand Riemann Hypothesis and prime-sum asymptotics (`Riemann K`), Sato--Tate equidistribution and group classification (`Sato2`), and classical $\Gamma_1(N)$ holomorphic/Maass Atkin--Lehner newform and elliptic-curve modularity corollaries (`Classical2`).
   - `T112 AutomorphicForms.UnramifiedPlaces` (236 files, 36,111 lines): proves Lusztig-style pointed based-ring rigidity in deep Weyl chambers (`BasedRings`), Kuznetsov/Voronoi/mirabolic/major-arc cusp-form rigidity (`Rigidity`), Hermite finiteness of unramified Langlands-group covers (`Hermite`), and potential automorphy / automorphic-to-Galois existence (`PotentialAutomorphy`).
   - `T282 AutomorphicForms.EigenvalueOneQuarter` (70 files, 9,679 lines): defines classical $\lambda = 1/4$ Maass cusp forms and `Quarter.EigenvaluesAreAlgebraic` (`Statement`, 24 lines) while devoting its 9,655-line body (`ExactProducts`, `Model.ProfileLaw`) to constructing directed systems of multiplicative Arakelov/Gaussian adelic lattice models (`ProfileModel.AdelicModel K`, `proposition_one`) over all number fields $K \subset \Omega$ consumed by `Reciprocity.FontaineMazur` (`T010`).
2. **101 statement and bridge topics (`T470`--`T695`, 506 files, 31,851 lines = 4.7% of the folder):** each `AutomorphicForms.GeneralLinear.<Sub>` topic is either a modular statement/interface layer whose theorems are proved in the matching subpackage `AutomorphicForms.GeneralLinear.Proofs.<Sub>` of `T004` and wired together in `T360`'s `EveryPlace.Assembly`, or one of the four cross-folder bridges (`BridgeRamanujan`, `BridgeLanglandsGroup`, `BridgeGalois`, `BridgeTransfers`). Every one of the 107 topics is mapped individually below.

---

### T360 `AutomorphicForms.GeneralLinear.EveryPlace` (7 files, 4,991 lines, 2,578 declarations)

**What it builds.** Defines the primary adelic cusp-form types and Ramanujan--Selberg / functoriality statements (`EveryPlace.Statement`, 489 lines) shared by `AutomorphicForms`, `GaussianModel`, `Functoriality`, `ArtinConjecture`, `Reciprocity`, and `Results`, and wires 2,400+ micro-theorems from `T004` together with `RamanujanBound.Main.ramanujan` (`GaussianModel.Ramanujan`) into `GeneralLinearForms.main` (`EveryPlace.Assembly`, 4,278 lines; `EveryPlace.Theorem`, 21 lines).

**Main objects.**

- `RamanujanSelberg.Ad F`, `Pl F`, `G F n`, `IsCuspForm \varphi`, `Form F` (`EveryPlace.Statement:32`--`:38`, `:113`): the adele ring $\mathbb{A}_F$ of a number field $F$, maximal ideals of $\mathcal{O}_F$, $\mathrm{GL}_n(\mathbb{A}_F)$, and continuous bounded nonzero $\mathrm{GL}_n(F)$-left-invariant functions $\varphi : \mathrm{GL}_n(\mathbb{A}_F) \to \mathbb{C}$ transforming by a character under the adelic scalar center and having vanishing constant terms along every standard $(i, n-i)$ block-unipotent radical `uni` ($0 < i < n$). *Variant:* requires uniform boundedness ($\exists C,\ \forall g,\ \|\varphi(g)\| \le C$) rather than moderate growth plus $K$- and $\mathcal{Z}(\mathfrak{g}_\infty)$-finiteness; `T020` (`Spectrum.Free.borelJacquet`) later proves equivalence on generating subspaces with classical $(\mathfrak{g}, K_\infty)$-automorphic cusp forms `IsAutomorphicCusp`.
- `RamanujanSelberg.Sat v \varphi a`, `IsUOperatorEigenfunction v i \varphi c`, `HasInfinitesimalCharacter \tau \varphi l` (`EveryPlace.Statement:62`, `:65`, `:101`): right-$\mathrm{GL}_n(\mathcal{O}_v)$-invariance with normalized fundamental Hecke eigenvalues $T_{v,i} \varphi = q_v^{i(n-i)/2} e_i(a) \varphi$ for $|a| = n$; parahoric $U_{v,i}$-operator eigenfunctions; and archimedean Capelli differential-operator eigenvalues $\operatorname{capelli}(u)\varphi = \prod_{z \in l}(u + z)\varphi$ at each embedding $\tau : F \hookrightarrow \mathbb{C}$. *Same* eigenvalues as classical Satake parameters and Harish-Chandra infinitesimal characters, defined directly via the explicit Capelli determinant of elementary Lie derivatives (`capelli`, `:93`) without universal enveloping algebra machinery.
- `RamanujanSelberg.IsTemperedAtPlace j \varphi`, `Form.Bounds f`, `Form.Tempered f`, `RealIsobaricSum F` (`EveryPlace.Statement:110`, `:119`, `:129`, `:133`): local temperedness witnessed by an almost-everywhere Satake-equivalent cusp form $\psi$ whose diagonal matrix coefficient on $\mathrm{SL}_n(F_v)$ lies in $L^p$ for every $p > 2$ (`HasAlmostSquareIntegrableCoefficient`, Kunze--Stein / Cowling--Haagerup--Howe criterion); the three Ramanujan--Selberg bounds ($|z| = 1$ for unramified Satake roots, $|c| \le q_v^{i(n-i)/2}$ for $U_{v,i}$-eigenvalues, and $2 \operatorname{Re} z \in \mathbb{Z}$ for archimedean Capelli parameters); and formal real-shifted isobaric sums $\boxplus_{i=1}^r f_i \otimes |\det|^{-x_i}$.

**Main theorems.**

- `GeneralLinearForms.main : Main.NoPremise ∧ Main.OnProducts ∧ Main.OnSoluble ∧ Main.OnTransfers ∧ Main.EveryPlaceTotallyRealConditional` (`EveryPlace.Theorem:6`):
  1. `NoPremise` (unconditional from `RamanujanBound.Main.ramanujan`): classical $\Gamma_0(N)$ Maass Hecke bounds $|c_m| \le d_n(m)$ and unit-circle Satake roots (`Main.Hecke`), plus for *every* number field $k$ and rank $n$: unramified Ramanujan $|z| = 1$ at *every* unramified place (`Main.Unramified k`: $\forall f, v, a,\ \mathrm{Sat}_v(f,a) \Rightarrow \forall z \in a,\ |z| = 1$) and quantitative Dirichlet-mean multiplicity one (`Main.MultOne k`: $\operatorname{Re} \mathcal{M}_\sigma(\mathbf{1}_{\operatorname{tr} a_v \neq \operatorname{tr} b_v}) \ge \frac{2}{(n_f + n_g)^2} - \varepsilon$ as $\sigma \to 1^+$).
  2. `OnProducts`, `OnSoluble`, `OnTransfers`, `EveryPlaceTotallyRealConditional`: upgrade weak quadratic/prime base change, automorphic induction, and Rankin--Selberg products to full every-place temperedness `Everywhere k` (including Selberg's archimedean conjecture $\operatorname{Re} z = 0$ for spherical Maass forms `SelbergConj k` and the $\mathrm{GL}_n(\mathbb{R})$ Laplace lower bound $\lambda \ge (n^3 - n)/24$ in `Main.Laplace`, e.g., $\lambda \ge 1/4$ for $n = 2$), Selberg-class membership, and Grand RH transfer from $\mathbb{Q}$ to $k$.

**Uses and used by.** Imports `T004 Proofs` (202 edges), `T510 Background` (5), `T034 GaussianModel.Ramanujan` (3), `T639` (3), `T631`/`T672`/`T609`/`T673` (4). Imported by `T020 NumberFields` (73), `T325 Assembly` (26), `T021 Results` (5), `T112 UnramifiedPlaces` (4), `T094 Reciprocity.AllWeights` (2), `T523` (2), `T542` (2), `T277` (1).

**Results fed.** Directly named in `ramanujan_selberg` (`GeneralLinearForms.Main.Laplace`, plus alias `ramanujan`); its core types (`RamanujanSelberg.Pl`, `G`, `Form`, `IsCuspForm`, `Sat`) appear across `Challenge.lean` and `Results/Main.lean`, and all 7 modules lie in the closure of 20+ `Results.*` theorems (2,464 theorems reached across 23 `Results`).

---

### T325 `AutomorphicForms.GeneralLinear.Assembly` (103 files, 6,671 lines, 574 declarations)

**What it builds.** Connects the global Langlands group constructed in `GaussianModel` to adelic cusp forms and Galois representations over $\mathbb{Q}$, $\mathbb{Q}(i)$, soluble towers, and general number fields. Its ten subfolders are `Towers` (2,375 lines: Dirichlet-mean inner products, degree-$1$ place density, cuspidal-sum orthogonality, idele-class characters, bounded pairings), `Artin` (1,289 lines: unitarization, Frobenius eigenvalues, Chebotarev/rigidity, strong Artin at every place and at $\infty$), `NumberFields` (556 lines), `Lifts` (486 lines: unitary diagonalization and cancellation for functorial lifts), `Eigenforms` (403 lines), `EulerProducts` (399 lines), `Statements` (392 lines) and `Statement` (352 lines), `Exponents` (280 lines), and `Theorems` (139 lines).

**Main objects.**

- `GeneralLinearForms.LanglandsGroupStatements.WeilReal`, `Completion \alpha \mu`, `Frame`, `Frame4` (`Assembly.Statement.RationalField:27`, `:38`, `:57`; `Statement.NumberFields:45`): the real Weil group $W_{\mathbb{R}} \le \mathbb{H}^\times$ realized inside real quaternions ($\mathbb{C}^\times \sqcup j \mathbb{C}^\times$); completed entire/polar Selberg-type functions $\Xi(s)$ satisfying **$\Xi(s) = 0 \Rightarrow \operatorname{Re} s = 1/2$** (`zeros`) and $\Xi(s) = \eta \overline{\Xi(1 - \bar{s})}$; the rational Langlands-group interface `Frame` ($Z$ equipped with $W_{\mathbb{R}} \xrightarrow{\iota} Z$, Frobenius elements $\mathrm{Fr}(p)$, unitary representations `Param Z d` bijecting with isobaric sums of `Eigenform n`, and `completes` attaching a zero-on-critical-line `Completion` to every unitary representation of $Z$); and its multi-field extension `Frame4` (open finite-index subgroups $\mathrm{sub}(E) \le Z$ of index $[E:\mathbb{Q}]$ with Frobenius conjugacy classes, induced trace/Euler-factor identity, finiteness of image when trivial on all conjugates of $\iota(\mathbb{C}^\times) \subset W_{\mathbb{R}}$, and Artin realization `artin`).
- `GeneralLinearForms.LanglandsGroupStatements.IsWeaklyAutomorphic \gamma`, `HasMeanInnerProduct \varphi \psi c`, `Ring R` (`Statements.GaussianFieldTowers:19`, `:24`, `:30`): Satake parameter systems $\gamma : \mathrm{Pl}(k) \to \operatorname{Multiset}(\mathbb{C})$ decomposing outside a finite set $S$ into unimodular cuspidal systems; the Dirichlet density inner product $\lim_{\sigma \to 1^+} \mathcal{M}_\sigma(\varphi \bar{\psi}) = c$; and $\lambda$-ring closure axioms (tensor product, conjugate, character twist, induction to $\mathbb{Q}$, restriction from $\mathbb{Q}$, and orthonormal trace decomposition).

**Main theorems.**

- `GeneralLinearForms.LanglandsGroupStatements.endInf : EndInf` (`Assembly.Theorems.InfinitePlacesArtin:20`): from a `Frame4` global Langlands group, matches cosets $Z / \mathrm{sub}(K) \simeq \operatorname{Hom}(K, \mathbb{C})$ so that the restriction of any unitary parameter $\rho$ to $g^{-1} \iota(\mathbb{C}^\times) g$ recovers the archimedean infinitesimal character (`AtInfinity`), establishes archimedean compatibility of compact-group functorial lifts (`LiftsAtInfinity`) and algebraic motive weights (`Weights`), proves irreducibility of Artin representations attached to cusp forms (`ArtinIrreducible`), and deduces everywhere-compatible Artin representations for all weight-$0$ ($\mathcal{Z}(\mathfrak{g}_\infty)$-trivial) eigenforms (`ArtinEverywhere`).
- `dirichletMeanRulesImplication_holds`, `cuspidalSumRulesImplication_holds`, `s_chr`, `s_eig`, `s_dec` (`Towers.{DirichletMeans:18, CuspidalSums:9, IdeleClassCharacters:29, Eigenforms:26, Decomposition:168}`): establish the Hilbert-orthogonality calculus of weakly automorphic Satake systems under Dirichlet means ($\langle \operatorname{tr} c, \operatorname{tr} c \rangle = 1$, $\langle \operatorname{tr} \gamma, \operatorname{tr} \delta \rangle \in \mathbb{N}$) and separation of Galois conjugates over $\mathbb{Q}$ by non-torsion Hecke character twists (`Sep`, `Chi`).

**Uses and used by.** Imports `T360 EveryPlace` (26 edges), `T004 Proofs` (5), `T616`/`T550`/`T557`/`T629`/`T573`/`T575` (7). Imported by `T020 NumberFields` (94), `T112 UnramifiedPlaces` (18), `T021 Results` (2).

**Results fed.** Directly named in `cusp_forms_equiv_irreducible_representations` (`IsWeaklyAutomorphic`); all 103 modules lie in the import closure of 20+ `Results.*` theorems (312 theorems reached across 23 `Results`).

---

### T004 `AutomorphicForms.GeneralLinear.Proofs` (4,884 files, 392,730 lines, 26,762 declarations)

**What it builds.** The largest topic in `AutomorphicForms` (392,730 lines across 4,884 small, modular `.lean` files organized into 95 subpackages under `AutomorphicForms.GeneralLinear.Proofs.*`). It supplies the complete analytic and local-representation proofs for every statement module in `AutomorphicForms.GeneralLinear.<Sub>` (`T481`--`T695`) and for `T360` (`EveryPlace.Assembly`). Its 95 subpackages group into six major proof programs:

1. *Godement--Jacquet standard $L$-functions at finite and archimedean places* (`GodementJacquet` 31,872 lines; `LocalZetaFunction` 24,079; `MatrixZetaIntegrals` 4,275; `SphericalZetaIntegral` 905; `StandardEntire` 564): matrix Schwartz--Bruhat spaces on $M_n(F_v)$ and $M_n(\mathbb{A}_F)$, matrix Fourier transforms and adelic Poisson summation on $M_n$, convergence of local and global matrix zeta integrals $\int_{\mathrm{GL}_n} \Phi(x) \langle \pi(x)v, \tilde{v} \rangle |\det x|^{s + (n-1)/2}\, d^\times x$, fractional-ideal generation of local $L$-factors, local functional equations, and entire continuation (away from $n = 1$ trivial-character poles) with bounded vertical-strip order.
2. *Archimedean harmonic analysis, Capelli operators, and archimedean converse theory* (`ArchimedeanModels` 31,122 lines; `ArchimedeanConverse` 22,430; `GammaMultiplicativity` 22,158; `ArchimedeanParameters` 18,894; `ArchimedeanBounds` 2,458; `GlobalArchimedeanVectors` 2,077; `LaplaceEigenvalues` 1,730; `HarishChandraFunction` 1,444; `DeterminantOperators` 826; `ComplexPlaces` 621): smooth vectors, approximate identities, Capelli center eigenvalues and Casimir/Laplace lower bounds $\lambda \ge (n^3 - n)/24$, Harish-Chandra spherical $\Xi$-function bounds and Kunze--Stein $L^{2+\varepsilon}$ integrability, archimedean local $\Gamma$-factors and their multiplicativity under Langlands classification, and the archimedean Cogdell--Piatetski-Shapiro converse theorem (gluing Whittaker gauges across places via twisted functional equations and Eisenstein vertical-line estimates).
3. *Jacquet--Piatetski-Shapiro--Shalika (JPSS) Rankin--Selberg theory and converse theorems* (`EigenvectorFromZeros` 21,142 lines; `ArchimedeanRankinSelberg` 20,363; `JacquetFunctionals` 18,224; `ConverseTheoremPreliminaries` 14,029; `EisensteinSums` 13,362; `ArchimedeanWhittakerIntegrals` 12,878; `RankinSelbergIntegrals` 10,926; `ForcedZeros` 3,838; `EulerProductPoles` 2,893; `GammaPoleCount` 2,542; `WhittakerExponentBound` 2,405; `JacquetShalikaBound` 2,305; `PoincareParseval` 2,145; `MirabolicExpansion` 2,027; `LevelCuts` 1,691; `LevelFunctionalEquation` 1,265; `FunctionalEquationLevel` 1,211): mirabolic Fourier--Whittaker expansions of cusp forms, uniqueness and nonvanishing of local Jacquet/Whittaker functionals, global unfolding against mirabolic Eisenstein series, archimedean and non-archimedean Whittaker asymptotics, the Jacquet--Shalika $|\alpha_v| < q_v^{1/2}$ bound and nonvanishing on $\operatorname{Re} s = 1$, pole-order matching, and extraction of local Hecke/cuspidal eigenvectors from zero-locus/functional-equation data (`EigenvectorFromZeros`).
4. *Non-archimedean spherical, Iwahori, and spinor/transfer local theory* (`IwahoriForms` 8,108 lines; `SpinorGroup` 5,066; `LocalSphericalIntegrals` 3,979; `LocalIntertwining` 3,935; `SphericalVectors` 3,598; `FiniteTemperedness` 3,580; `LocalLevelBound` 3,232; `CayleyRelation` 2,233; `SymmetricFunctions` 1,774; `TemperedSphericalParameters` 1,642; `TemperedEverywhere` 1,268): Satake isomorphism via spherical Whittaker/Macdonald formulas, Gindikin--Karpelevich local intertwining operators, Iwahori--Hecke principal-series embeddings, conductor/level bounds, and Clifford/spinor Lifting computations (`SpinorGroup`, `CayleyRelation`).
5. *Adelic reduction theory, classical Maass bridges, and Selberg class* (`ReductionTheory` 7,152 lines; `AdelicAnalysis` 5,392; `ClassicalMaassForms` 3,205; `ClassicalHecke` 2,244; `SelbergMembership` 2,042; `SmoothVectors` 1,290; `BoundedCoefficients` 1,317): Siegel domains for $\mathrm{GL}_n(\mathbb{A}_K)$, compactness modulo center of cusp supports, unique $\mathrm{GL}_n(\mathbb{A}_K)$-invariant probability measure on $\mathrm{GL}_n(K) Z(\mathbb{A}_K) \backslash \mathrm{GL}_n(\mathbb{A}_K)$, classical-to-adelic Maass dictionary on $\Gamma_0(N) \backslash \mathrm{GL}_n(\mathbb{R})$, and verification of the Selberg-class axioms (`SelbergMembership`, critical-line reflection).
6. *Dirichlet-series separation, character twists, and soluble-tower functoriality propagation* (`RecurrencesAndSeparation` 6,346 lines; `ProductsFromTransfers` 2,540; `ExactTransfers` 2,275; `ClassAdmissibility` 1,963; `KernelsHeckeCharacters` 1,289; `DirichletAnalysis` 1,151; `QuadraticCharacters` 1,094; `TwistsAndSmoothing` 1,078; `PrimeOrderCharacters` 954; `HeckeCharacterExistence` 925; `WeakTransferTowers` 895; `TraceMeans` 875; `CharacterExtension` 840; `AdditiveExponents` 838; `PairGroupings` 812; `LiftsWithoutProducts` 784; `IsobaricUniqueness` 710; and 25 smaller analytic-number-theory subpackages).

**Main objects & theorems.**

- Because `T004` is engineered as the proof backend for the statement topics `T481`--`T695`, its public definitions live in those statement modules while `T004` exports 22,361 theorems in `GeneralLinearForms.Proofs₂.*` (and `<Sub>.*Main`), e.g.:
  - `HarishChandraFunction_xi.{LF, f, E}` (`Proofs.HarishChandraFunction.{HaarMeasureComparison:13, InterpolationInequality:16}`): the local spherical Harish-Chandra function $\Xi_v(g) = \int_{K_v} \delta_B(k g)^{1/2}\, dk$ and its $L^{2+\varepsilon}$ torus decay estimates (`TorusBound`), feeding `T020` Kunze--Stein temperedness.
  - `SelbergMembership_one.{st, invGammaProd_ne_zero_of_re_pos, eul_ne}` (`Proofs.SelbergMembership.CuspForm.{CriticalLineReflection:19, :35, EulerFactors:34}`): nonvanishing of Euler and $\Gamma$-factors on $\operatorname{Re} s > 0$ / $\operatorname{Re} s \ge 1$ and Selberg-class functional-equation reflection for $\mathrm{GL}_n$ cusp forms.
  - `AdelicCuspForms.{uni_add, uni_rat}` (`Proofs.AdelicAnalysis.AdelicGroup.UnipotentFundamentalDomain:16`, `:24`): compact unipotent fundamental domains $(N(\mathbb{A}_K)/N(K))$ for all block-unipotent radicals.
  - `ArchimedeanConverse.Automorphy.Main`, `GodementJacquet.*.Main`, `ArchimedeanRankinSelberg.*.Main`, `EigenvectorFromZeros.*.Main`: the 230 `*.Main` modules consumed directly by `T360` (`EveryPlace.Assembly`, 202 import edges) and `T519` (`InducedSystems`, 170 edges).

**Uses and used by.** Imports the small `AutomorphicForms.GeneralLinear.<Sub>` statement topics (`T481` 191 edges, `T515` 184, `T487` 149, `T505` 148, `T507` 146, `T494` 137, `T516` 120, `T509` 111, `T550` 101, `T528` 91, `T539` 90, `T521` 89, `T662` 80, `T540` 80, etc.). Imported by `T360 EveryPlace` (202 edges), `T519 InducedSystems` (170), `T020 NumberFields` (45), `T470 BridgeRamanujan` (7), `T094 Reciprocity.AllWeights` (6), `T325 Assembly` (5), `T523 BridgeTransfers` (4), `T277 Reciprocity.LocalLanglands` (3), `T021 Results` (2), `T112 UnramifiedPlaces` (2).

**Results fed.** 1,116 modules lie in the direct `Results` import closure, and **22,885 to 22,888 theorems** of `T004` are reached in the declaration graph of 23 of the 24 non-alias `Results.*` theorems (every theorem in `Results` except `p_curvature_theorem`!).

---

### T020 `AutomorphicForms.GeneralLinear.NumberFields` (1,953 files, 202,559 lines, 20,399 declarations)

**What it builds.** Constructs the full representation-theoretic, $L$-function, functoriality, converse-theorem, Grand-Riemann, Sato--Tate, and classical-newform edifice for $\mathrm{GL}_n(\mathbb{A}_K)$ over *every* number field $K$, bridging the global Langlands group of `GaussianModel` and the Galois reciprocity of `Reciprocity` to `Results`. Its 14 subtrees are `AutomorphicForms` (75,276 lines: cuspidal spectrum, Borel--Jacquet, Flath/local components, analytic newvectors, Steinberg and soluble-field converse, cyclic base change, Asai and compact-group lifts, Langlands-group uniqueness/isogeny, Sato--Tate, classical newforms, examples), `LFunctions` (46,058 lines: Godement--Jacquet and Rankin--Selberg completions, circle-method and supercuspidal converse theorems, Deligne--Langlands root numbers, conductor growth), `PadicGroups` (22,651 lines: Whittaker/Kirillov models, cuspidal support, Bernstein--Zelevinsky segments, Langlands classification, local Langlands bijection and Henniart characterization), `Statements` (16,031 lines: `Representations`, `Spectrum`, `SatoTate`, `ClassicalForms`, `LanglandsGroup`, `WeilGroup`), `GaloisRepresentations` (9,636 lines: Weil--Deligne, Sato--Tate groups and components, arithmetic reciprocity), `TraceFormula` (7,454 lines: twisted trace formula and orbital matching), `Motives` (6,169 lines: Betti--Hodge numbers and automorphy of varieties), `Analysis` (3,636 lines: Hodge theorem), `ClassFieldTheory` (3,545 lines: Weil forms), `LieTheory` (3,404 lines: compact Lie group classification for Sato--Tate), `HarmonicAnalysis` (2,898 lines: Kunze--Stein convolution), `RealGroups` (2,655 lines), `HeckeAlgebras` (1,097 lines), and `EllipticCurves` (90 lines).

**Main objects.**

- `GeneralLinearForms.MainStatements₂.CuspidalRep K`, `CuspidalRep.Component \pi v`, `CuspidalRep.Invariants \pi`, `Isobaric K` (`Statements.Representations.Statement:39`, `:81`, `:101`, `:112`): a cuspidal automorphic representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_K)$, defined as a nonempty $L^2(\mathrm{GL}_n(K)Z(\mathbb{A}_K)\backslash\mathrm{GL}_n(\mathbb{A}_K))$-topologically irreducible right-translation orbit `generated \varphi` of bounded cusp forms; its local irreducible smooth admissible unitary representation $\sigma_v$ on $\mathrm{GL}_n(K_v)$ (`Component`); its Godement--Jacquet local $L$-polynomial roots `roots v`, minimal mirabolic conductor exponent `conductor v` (with exact oldform dimension $\binom{n - 1 + j}{n - 1}$ at level $c_v(\pi) + j$!), local root number `rootNumber v`, and Capelli exponents `exponents \tau`; and multisets `Isobaric K = Multiset (CuspidalRep K)` encoding isobaric sums. *Same* invariants as Jacquet--Shalika / JPSS / Casselman--Miyake($n=2$)-Jacquet--Piatetski-Shapiro--Shalika($\mathrm{GL}_n$) newvector theory, defined without choosing a non-canonical restricted tensor product factorization upfront (Flath's decomposition is then proved separately as a theorem).
- `GeneralLinearForms.MainStatements₂.Spectrum.{IsL2Cusp, IsAutomorphicCusp, Exhausts, Matches}` (`Statements.Spectrum.CuspidalSpectrumStatement:47`, `:90`, `:63`, `:100`): the Hilbert discrete direct-sum decomposition of $L^2_{\mathrm{cusp}}(\mathrm{GL}_n(K)\backslash \mathrm{GL}_n(\mathbb{A}_K), \eta)$ with multiplicity one (`once`), and the algebraic direct-sum decomposition of smooth moderate-growth $K_\infty$-finite $\mathcal{Z}(\mathfrak{g}_\infty)$-finite cusp forms `IsAutomorphicCusp` into simple admissible $(\mathfrak{g}_\infty, K_\infty) \times \mathrm{GL}_n(\mathbb{A}_K^\infty)$-modules (`borelJacquet`).
- `GeneralLinearForms.MainStatements₂.{Lifts K, Extension K E, CuspidalityCriterion \pi, IsCompletion P \mu T \Lambda, Riemann K}` (`Representations.Statement:155`, `:175`, `:198`, `:206`, `:217`): unique functorial lift `IsLift \pi r P` along *every* continuous unitary representation $r : \prod_{i=1}^s \mathrm{U}(n_i) \to \mathrm{U}(m)$ (including dual, tensor product, $\operatorname{Sym}^k$, $\bigwedge^k$); base change, automorphic induction, tensor induction (rank $n^{[E:K]}$), and quadratic Asai lifts $\mathrm{As}^{\pm}$ (rank $n^2$); complete cuspidality criteria for $\pi \boxtimes \pi'$, $\operatorname{Sym}^k \pi$, $\bigwedge^k \pi$, and general simple $r(\pi)$; and the completed order-$1$ entire function $\Lambda(s, P)$ with exact functional equation, poles at $s \in \{i u, 1 + i u\}$ counted by `isobaricPoleOrder u`, **Grand Riemann Hypothesis $\Lambda(s, P) = 0 \Rightarrow \operatorname{Re} s = 1/2$**, and prime-power sum error $O(x^{1/2} (\log x)^2)$.
- `GeneralLinearForms.MainStatements₂.Classical2.{AtkinLehner, Newforms, AutomorphicFormDictionary, Discriminant, Curves}` (`ClassicalForms.Statement:102`, `:126`, `:153`, `:178`, `:193`): unified classical $\Gamma_1(N)$ holomorphic ($k = w + 1$) and Maass ($\lambda = 1/4 + t^2$) newform theory, including `noQuarter` (every level-$N$ trivial-character $\lambda = 1/4$ Maass cusp form vanishes identically when $N$ is squarefree!), bidirectional weight-$1$/$\lambda=1/4$ Artin representation correspondence over $\mathbb{Q}$, Ramanujan's $\Delta$ ($\tau(2) = -24$, $|\tau(n)| \le d(n) n^{11/2}$, RH on $\operatorname{Re} s = 6$, Sato--Tate $\frac{1}{2\pi}\sqrt{4-t^2}$ law, and cuspidality of $\operatorname{Sym}^m \Delta$ for *all* $m \ge 1$), and modularity of all elliptic curves over $\mathbb{Z}$ and over good/arbitrary number fields $K$.

**Main theorems.**

- `GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers` (invoked directly in `Results/Main.lean:179` and `MaassForms/ComplementsMain.lean:15` on `Collection.Top.transfers`): discharges `Foundations K`, `Ramanujan \pi`, `Lifts K`, `Extension K E`, `Mackey K`, `CuspidalityCriterion \pi`, `Riemann K`, `Spectrum.Free`, `Classical2.Free`, `Sato2.{onGood, onTransfers, free}` (`SatoTate.Theorem:111`, `:162`, `:178`), and global Langlands-group uniqueness up to isogeny (`LanglandsGroupUniqueness`) for all number fields $K$.
- `GeneralLinearForms.LocalBijection.more : LocalLanglandsCorollaries ∧ OfGeneric ∧ Complements ∧ LocalLanglandsPremises` (`PadicGroups.LocalLanglandsCorollaries.Main:104`): proves unconditionally over all number-field completions the full local Langlands bijection, Weil--Deligne monodromy/Frobenius dictionary, JPSS local pair factors, Bernstein--Zelevinsky segment/Langlands-quotient classification, generic Whittaker criterion, conductor/level equality with Artin exponent, and Henniart uniqueness.
- `GeneralLinearForms.Converse.conv : SupercuspidalConverseTheorem` (`LFunctions.SupercuspidalConverse.Main:17`) and `CircleMethodConverse`: prove the converse theorems from twisted $L$-functions via the $\Delta$-operator, Steinberg--Kirillov vectors, and circle-method zeta integrals.

**Uses and used by.** Imports `T325 Assembly` (94 edges), `T360 EveryPlace` (73), `GaussianModel` topics (`T037` 53, `T012` 49, `T051` 31, `T191` 24, `T006` 24, `T028` 18, `T450` 13, `T376` 11, `T643` 10, `T034` 10, `T310` 9, `T008` 9, `T084` 8), and `T004 Proofs` (45). Imported directly by `T021 Results` (92 edges!), `T112 UnramifiedPlaces` (88), `T277 Reciprocity.LocalLanglands` (18), `T094 Reciprocity.AllWeights` (5), `T508` (3), `T006` (2).

**Results fed.** Directly named in `cusp_forms_are_covers` and `cusp_forms_equiv_irreducible_representations`, and heavily imported by `Results/Clauses/*` and `Results/AllFields/*` to feed **all 23** non-$p$-curvature `Results.*` theorems (up to **12,319 theorems** reached in `automorphic_to_galois` and ~9,810--9,851 across `ramanujan_selberg`, `grandRiemann`, `functoriality_all_representations`, `base_change_induction_strong_artin`, `eigenvalueOneQuarter`, `galois_to_automorphic`, `hasse_weil_smooth_proper`, `section_conjecture_theorem`, and `shtuka_correspondence_theorem` [4,746 theorems]).

---

### T112 `AutomorphicForms.UnramifiedPlaces` (236 files, 36,111 lines, 3,873 declarations)

**What it builds.** Proves four interconnected rigidity and potential-automorphy theorems from unramified-place data: (1) `Rigidity` (18,602 lines: Kuznetsov trace formula, Voronoi summation with Gauss sums and Mellin continuation, mirabolic Eisenstein unfolding and horosphere Parseval identities, Poincaré series, and major-arc short-vector bounds proving `CuspFormRigidity.s_rigid`), (2) `PotentialAutomorphy` (9,678 lines: assembling `s_rigid` with lattice/Eichler--Shimura inputs to deduce automorphy over $\mathbb{Q}$, potential automorphy, and Galois representation existence `AlgebraicFormsHaveRepresentations F`), (3) `BasedRings` (4,879 lines: Lusztig-style pointed based-ring rigidity in deep Weyl chambers via $\rho$-shifts and positive-semidefinite Gram forms), and (4) `Hermite` (775 lines: Hermite--Minkowski finiteness of open normal subgroups of bounded index in the Langlands group unramified outside a finite set of primes), plus `LocalGroups` (727 lines) and 12 small Hodge--Riemann/Gram-matrix support topics.

**Main theorems.**

- `UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.s_rigid : Rigid` (`Rigidity.Assembly.Main:33`): combines Petersson Hilbert-space spectral decomposition, Sobolev and analytic-newvector bounds, Kuznetsov geometric/spectral matching, and Voronoi/Godement--Jacquet kernel continuation to prove rigidity of cusp-form families from unramified Hecke data.
- `UnramifiedPlaces.{automorphy_second, potential_second, existence_second}` (`PotentialAutomorphy.Assembly.Main:7`--`:11`): given `AdelicTransferComparison.Transfers`, deduce `NoTransfers.AutomorphyOverRat`, `Descent.Potential`, and `ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F` for every number field $F$ from `s_rigid` and `PotentialAutomorphy.lattice`.
- `UnramifiedPlaces.BasedRingRigidity.{basedRingFarCase_holds, core_of}` (`BasedRings.Main:13`, `:42`): in a pointed based ring $(L, D, \Phi)$ with asymptotic Gram-norm decay `R.far` deep in every Weyl chamber $m\rho \circ w^{-1} + \kappa$, proves integrality of asymptotic inner-product coefficients $R.u(w,\kappa) \in \mathbb{Z}$ and deduces `BasedRingMainStatement` across chamber walls by induction on simple transpositions of $S_n$.
- `UnramifiedPlaces.{HasTower.finite, eventually_mem_of_unramified}` (`Hermite.Main:10`, `:24`): proves finiteness of open normal subgroups $V \trianglelefteq Z$ of index dividing $n$ in a Langlands-group cover that contain all zero-position period elements of length $\log p$ for $p$ in a cofinite set of primes $S$.

**Uses and used by.** Imports `T020 NumberFields` (88 edges), `T325 Assembly` (18), `GaussianModel` (`T191` 12, `T051` 11, `T105` 6, `T034` 5, `T446` 3, `T028` 3, `T012` 2, `T037` 2), `T360 EveryPlace` (4), `T094 Reciprocity.AllWeights` (3), `T004 Proofs` (2). Imported by `T105 GaussianModel.TensorProducts` (1), `T376 GaussianModel.FormsAsCovers.Correspondence` (1), `T020 NumberFields` (1).

**Results fed.** All 236 modules lie in the import closure of 20+ `Results.*` theorems (2,394 theorems reached across 21 `Results`).

---

### T282 `AutomorphicForms.EigenvalueOneQuarter` (70 files, 9,679 lines, 755 declarations)

**What it builds.** *Definitions, not names note:* only the 24-line file `AutomorphicForms.EigenvalueOneQuarter.Statement` is about classical $\lambda = 1/4$ Maass cusp forms on the upper half-plane (defining `Quarter.IsMaassForm`, `Quarter.maassHecke`, and `Quarter.EigenvaluesAreAlgebraic`, whose proof lives in `Results.Clauses.AutomorphicForms.MaassForms.ComplementsMain`). The remaining 69 files (9,655 lines: `ExactProducts`, 8,390 lines; `Model.ProfileLaw`, 1,265 lines) build an Arakelov / Gaussian-model **ultralimit system of multiplicative adelic lattice models** `ProfileModel.AdelicModel K` over every number field $K$ inside any characteristic-$0$ field $\Omega$, importing `GaussianModel.AbcAndZeta` and feeding `Reciprocity.FontaineMazur` (`T010`, where weight-zero finiteness and algebraicity are proved!).

**Main objects.**

- `Quarter.IsMaassForm N \chi f`, `Quarter.maassHecke \chi n f`, `Quarter.EigenvaluesAreAlgebraic` (`EigenvalueOneQuarter.Statement:8`, `:15`, `:19`): smooth bounded $\Gamma_0(N)$-automorphic cusp forms $f : \mathbb{H} \to \mathbb{C}$ of Nebentypus $\chi$ satisfying $-y^2 \Delta f = \frac{1}{4} f$ (Laplace eigenvalue $\lambda = 1/4$, corresponding to Galois weight $0$ / archival $s = 0$), normalized Hecke operators $T_n f(z) = n^{-1/2} \sum_{ad=n} \chi(a) \sum_{b=0}^{d-1} f((az+b)/d)$, and the statement that every nonzero Hecke eigenform of eigenvalue $1/4$ has algebraic Hecke eigenvalues $a_n \in \overline{\mathbb{Q}}$ for all $n \ge 1$. *Same* classical notion as Selberg / Gelbart--Jacquet / Buzzard--Taylor $\lambda = 1/4$ Maass eigenforms.
- `ExactProducts.Family K`, `ProfileModel.AdelicModel K`, `ProfileModel.IsGood A`, `ProfileModel.Extends \sigma A A'` (`ExactProducts.Basic.Main:21`, `:126`; `Model.ProfileLaw:1019`, `:1025`): convex homogeneous degree/defect families over $\mathcal{O}_K$ split along positive-primitive profile formulas (`Tame.part`, `Rigid`), yielding an `AdelicModel K` whose global Gaussian action has multiplicative dimensions (`DimensionsMultiply`), whose local $\mathfrak{p}$-adic lattice filtrations have multiplicative lengths and distributive interval frames (`LengthsMultiply`, `Frames`, `frame_distributive`), and whose invariant Arakelov degree functional $\eta$ satisfies Hadamard/price bounds and exact functorial base-change compatibility `Extends` across field embeddings $\sigma : K \hookrightarrow K'$. *New* library-specific Arakelov-model construction.

**Main theorems.**

- `ExactProducts.exists_model (K : Type) [Field K] [NumberField K]` (`ExactProducts.Basic.Main:126`): extracts a rigid convex degree family from `exists_good K` (`0 < nu X.J` via coin site-variance $4$) and constructs an `AdelicModel K` with `DimensionsMultiply`, `LengthsMultiply` at every prime $\mathfrak{p}$, frame interval containment, and an invariant subadditive height $\eta$.
- `ProfileModel.exists_system` and `ProfileModel.proposition_one (\Omega : Type) [Field \Omega] [CharZero \Omega]` (`Model.ProfileLaw:1032`, `:1076`): take a directed ultralimit of `AdelicModel L` along the poset of all number fields $K \subseteq L \subset \Omega$ (using compactness of invariant heights `isCompact_heights`) to produce a compatible family $(A_K)_{K \in \mathrm{Fields}(\Omega)}$ satisfying `IsGood (A K)` and `Extends` for every inclusion $K \subseteq K'$, together with exact local coker valuation `scalar_eq` (`:1197`) and monotonicity of box degrees `Extends.boxDeg_le` (`:1138`).

**Uses and used by.** Imports `T080 GaussianModel.AbcAndZeta` (13 edges), `T048 ForMathlib` (4), and `Mathlib` locally-convex / ultrafilter analysis. Imported directly by `T010 Reciprocity.FontaineMazur` (3 edges) and `T021 Results` (1 edge).

**Results fed.** `Quarter.EigenvaluesAreAlgebraic` is the first conjunct of `eigenvalue_one_quarter_implies_artin` (`Results/Main.lean:168`, and alias `eigenvalueOneQuarter`); through `T010 Reciprocity.FontaineMazur`, 69 of its 70 modules lie in the closure of 21 `Results.*` theorems (89 theorems reached across `artin_type_implies_artin`, `eigenvalue_one_quarter_implies_artin`, `purity_and_riemann_hypothesis`, `arithmetic_representations_de_rham`, `periodRings`, etc.).

---

### T470 `AutomorphicForms.GeneralLinear.BridgeRamanujan` (23 files, 1,586 lines, 217 declarations)

**What it builds.** Proves that Mathlib's concrete complex field $\mathbb{C}$ and adele ring $\mathbb{A}_E$ of a number field $E$ satisfy, and up to topological ring isomorphism uniquely realize, the Mathlib-free first-order topological ring axioms (`Ops`, `IsComplex`, `IsAdeles`, `IsPlace`, `IsCusp`, `IsSat`) used by the `Challenge` interface and cross-folder transfer bridges. It establishes local compactness, compact adelic box exhaustion, and strong approximation for $\mathbb{A}_E$, identifies minimal idempotents $e \in \mathbb{A}_E$ orthogonal to the archimedean idempotent $\varepsilon$ with finite places $v \in \mathrm{Pl}(E)$ of residue cardinality $q_v$, matches double-coset Hecke eigenvalues with `RamanujanSelberg.Sat`, and proves equivalence between integral-over-$N(\mathbb{A}_E)/N(E)$ cuspidality and finite-convex-combination uniform decay of unipotent translates (`IsCusp`).

**Main objects.**

- `GeneralLinearForms.RamanujanBridge.Ops T`, `IsTop T`, `IsComplex b`, `IsAdeles b \iota \varepsilon` (`BridgeRamanujan.Statement:10`, `:38`, `:44`, `:50`): bare arithmetic operations $(+, \cdot, -, 0, 1)$, weakly locally compact Hausdorff $\mathbb{Q}$-algebra axioms, and dense-box characterizations of $\mathbb{C}$ (basis $b = (1, i)$ with $i^2 = -1$) and of $\iota : E \hookrightarrow \mathbb{A}_E$ with archimedean projection idempotent $\varepsilon^2 = \varepsilon$ via the pair map $(x,y) \mapsto \varepsilon \iota(x) + (1-\varepsilon)\iota(y)$. *New* library-specific self-contained axiomatization of $\mathbb{C}$ and $\mathbb{A}_E$ avoiding external Mathlib typeclasses in statement signatures.
- `GeneralLinearForms.RamanujanBridge.IsPlace e \varepsilon q`, `IsCusp \iota \varphi`, `IsSat e s \varphi \alpha`, `Claim` (`BridgeRamanujan.Statement:68`, `:77`, `:84`, `:90`): idempotent characterization of a finite place ($e^2 = e \neq 0$, $\varepsilon e = 0$, minimal among idempotents, residue representatives $\rho : \mathrm{Fin}\,q \to T$ modulo topologically nilpotent `Small` elements), constant-term vanishing via uniform $\varepsilon$-averaging over $k$-th parabolic unipotent translates `Uni k`, unramified double-coset Hecke eigenrelations with $s^2 = q$, and the abstract unramified Ramanujan statement $\neg\mathrm{Small}(\alpha_i) \land \neg\mathrm{Small}(\alpha_i^{-1})$. *Variant* of classical adelic cusp-form and Satake definitions reformulated purely in terms of ring operations and topological neighborhoods of $0$.

**Main theorems.**

- `GeneralLinearForms.RamanujanBridge.Top.{cx_holds₃, cxU_holds, ad_holds, adU_holds₂}` (`BridgeRamanujan.Main:23`, `:25`, `:31`, `:32`): $\mathbb{C}$ satisfies `IsComplex ![1, Complex.I]` and any `IsComplex c` admits a continuous ring isomorphism $\Psi : C \simeq_{+\cdot} \mathbb{C}$; for every number field $E$ with $\mathbb{Q}$-spanning tuple $b$, `(algebraMap E (Ad E), eps E)` satisfies `IsAdeles b`, and any `(T, \iota, \varepsilon)` satisfying `IsAdeles b \iota \varepsilon` is topologically ring-isomorphic to $\mathbb{A}_E$ compatibly with $E$ and $\varepsilon$.
- `GeneralLinearForms.RamanujanBridge.Top.{s_Ra_adelesLocallyCompact, adele_basic_properties, adelic_box, adelic_strong_approximation₂}` (`BridgeRamanujan.Main:26`--`:30`): discharges `AdelicAnalysis.{AdelesLocallyCompact, St_bas, St_box, St_sa}` from `T004 Proofs`, giving local compactness of $\mathbb{A}_E$, compactness of $\mathrm{box}(R)$, and compactness of $\mathbb{A}_E / E$.
- `GeneralLinearForms.RamanujanBridge.Top.equiv` (`BridgeRamanujan.Main:40`): proves `RamanujanBridge.Claim` $\Longleftrightarrow$ $\forall E,\, \forall f : \mathrm{Form}(E),\, \forall v, a,\, \mathrm{Sat}_v(f.\varphi, a) \implies \forall z \in a,\, |z| = 1$ (equivalence between the `Ops`-based and Mathlib-based unramified Ramanujan statements).

**Uses and used by.** Imports `T004 Proofs` (7 edges), `T034 GaussianModel.Ramanujan` (2), `T579 AdelicAnalysis` (1), `T623 SymmetricFunctions` (1), and `Mathlib` filter/Hausdorff topology. Imported by `T523 BridgeTransfers` (3 edges), and its declarations (`Mat`, `Iso`, `Ops`, `IsAdeles`) are referenced across `Challenge`, `T508`, `T517`, `T523`, `T020`, and `Reciprocity`.

**Results fed.** All 23 modules lie in the import closure of 16+ `Results.*` theorems (145 theorems reached across 21 `Results`, including `ramanujan_selberg`, `galois_to_automorphic`, `automorphic_to_galois`, `functoriality_all_representations`, `riemann_hypothesis_automorphic_and_sato_tate`).

---

### T481 `AutomorphicForms.GeneralLinear.ArchimedeanModels` (54 files, 1,302 lines, 269 declarations)

**What it builds.** Formulates the definitions and 54 sub-module `Prop` theorem signatures for archimedean local representation theory and local Godement--Jacquet analytic continuation of adelic cusp forms on $\mathrm{GL}_n(\mathbb{A}_k)$. It sets up closed $G_\infty$-invariant level-$M$ cusp-form subspaces $\mathcal{U} \subset C_b(\mathrm{GL}_n(\mathbb{A}_k))$, rapidly integrable archimedean convolution kernels, polynomial bump annihilators of normalized principal series (`PrincipalSeriesIsotypicAnnihilator`), Harish-Chandra admissibility (`CuspFormAdmissibility`), Capelli determinant operators shifting Godement--Jacquet matrix zeta integrals by $s \mapsto s + 1/d_{\mathbb{K}}$, Borel-equivariant pairing functionals, and embedding of $\mathcal{U} \neq 0$ into a normalized principal-series Whittaker model (`PrincipalSeriesModelExists`).

**Main objects.**

- `GeneralLinearForms.ArchimedeanModels.partialDerivDet`, `conjDerivDet`, `GodementJacquetIntegralLeft`, `GodementJacquetIntegralRight` (`ArchimedeanModels.Defs:18`, `:19`, `:23`, `:25`): holomorphic and antiholomorphic $n \times n$ determinant differential operators $\det(\partial_{a,b})$ on $\mathrm{GL}_n(\mathbb{K})$ ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, normalized by $d_{\mathbb{K}} = [\mathbb{K}:\mathbb{R}]$) and left/right archimedean matrix zeta integrals $\int_{\mathrm{GL}_n(\mathbb{K})} \Psi(y)\, w(g j(y^{\pm 1}))\, \chi(\det y)^{\pm 1} |\det y|_{\mathbb{K}}^{(n \mp 1)/2}\, d^\times y$. *Same* classical archimedean Godement--Jacquet zeta integrals and Cayley--Capelli determinant operators.
- `GeneralLinearForms.ArchimedeanModels.SmoothVectorSpace`, `IsRapidlyIntegrableKernel`, `cJ` (`ArchimedeanModels.SmoothRepresentationDefs:19`, `KernelOperatorDefs:23`, `:24`): space of smooth vectors inside an invariant cusp-form subspace together with archimedean kernel convolution $c_J(\mu, A, i, F, v)(g) = \int_{\mathrm{GL}_n(\mathbb{K})} F(x)\, v(g \cdot j_{A,i}(x))\, d^\times x$ for rapidly decaying kernels $F$. *Variant* specialized to bounded continuous adelic cusp-form spaces rather than abstract Fréchet Casselman--Wallach modules.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ArchimedeanModels.PrincipalSeriesModelExists` (`ArchimedeanModels.Statement:14`): for every number field $k$, self-dual Haar measure $\mu$ on $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, uniform infinite-place identification $A : E_\infty \simeq \mathbb{K}^\iota$, sign $c \in \{\pm 1\}$, cusp form $f$, modulus $M$, and nonzero closed $G_\infty$-invariant level-$M$ subspace $\mathcal{U}$ in the cuspidal class of $f$, there exist archimedean parameter lists $L : \iota \to \mathrm{List}(\mathbb{Z} \times \mathbb{C})$ satisfying `IsArchimedeanParameterList \mu A f L` and realizing a principal-series Whittaker model `HasPrincipalSeriesWhittakerModel \mu A c L \mathcal{U}`:
  $$\forall (\varphi_i)_{i \in \iota} \in \prod_{i \in \iota} \mathrm{Ind}_B^{\mathrm{GL}_n(\mathbb{K})}(L_i),\quad \exists v \in \mathcal{U}^{\infty},\quad W_c(v)(y \cdot j_\infty(x)) = \kappa(y) \prod_{i \in \iota} W_{\mu,c,L_i}(\varphi_i)(x_i).$$
- `GeneralLinearForms.ArchimedeanModels.{CuspFormAdmissibility, GodementJacquetEntireQuotient}` (`ArchimedeanModels.Statement:16`, `:18`): finite-dimensionality of level-$M$ cusp-form subspaces in a fixed cuspidal class with $K_\infty$-translates constrained to a finite-dimensional space $\mathcal{T}$, and entireness of $l(s)\, Z_{\mathrm{GJ}}(\Psi, f.\varphi, s, g)$ for polynomial-times-Gaussian test functions $\Psi$ over totally real $k$ once $l(s), l'(s)$ cancel the archimedean $\Gamma_{\mathbb{R}}$-poles of $L(\tau)$.

**Uses and used by.** Imports `T509 ArchimedeanParameters` (4 edges), `T539 ArchimedeanWhittakerIntegrals` (2), `T487 GammaMultiplicativity` (2), `T572 ArchimedeanWhittaker` (1), `T607 ClassAdmissibility` (1), `T661 HighlyRamifiedCharacters` (1), `T516 ArchimedeanRankinSelberg` (1), `T505 GodementJacquet` (1), `T510 Background` (1), and `Mathlib`. Imported by `T004 Proofs` (191 edges), `T509` (5), `T494 ArchimedeanConverse` (4), `T558 ClassicalMaassForms` (2), `T521 EisensteinSums` (2), `T593 LaplaceEigenvalues` (2), `T573`, `T599`, `T618`, `T557`.

**Results fed.** 44 of its 54 modules lie in the import closure of 16+ `Results.*` theorems through `T360 EveryPlace` and `T004 Proofs`.

---

### T487 `AutomorphicForms.GeneralLinear.GammaMultiplicativity` (34 files, 1,055 lines, 232 declarations)

**What it builds.** Defines the non-archimedean local torus power series, unfolded $\mathrm{GL}_{m+1} \times \mathrm{GL}_m$ pair zeta integrals, Laurent-polynomial Whittaker families on the algebraic torus $\mathrm{Tor}(n) = (\mathbb{C}^\times)^n$, and complex-analytic root-rotation lemmas needed to prove multiplicativity of local $\gamma$-factors and rationality of local Rankin--Selberg zeta integrals at ramified and Iwahori places. Its complex-variable lemmas (`EntireFunctionLemmas`, `ZerosUnderRotations`, `EqualRoots`) force equality of root multiplicities $m_z(P) = m_z(Q)$ on $\mathbb{C}^\times$ from functional equations twisted by infinitely many unit-circle roots $\zeta \in Z$ (`ZerosUnderRotationsNonzero`), converting global Dirichlet-character twist functional equations into exact local $\gamma$-factor polynomial identities.

**Main objects.**

- `GeneralLinearForms.GammaMultiplicativity.UnfoldedPairIntegral`, `mK`, `LocalTorusSeries`, `Lc` (`GammaMultiplicativity.Defs:22`, `:28`, `:29`, `:30`): unfolded global pair integral $Z(-c, w_H(c,\Phi), \Xi \otimes (\chi \circ \det), s - 1/2)$, normalized integral $m_K(u, f)$ over the maximal compact subgroup $\mathrm{GL}_m(\mathcal{O}_{k_u})$ via the adelic box $B_0(k,m)$, and local torus Laurent coefficients
  $$L_c(u, \varpi, f, j) = \sum_{\substack{l \in \mathbb{Z}^m \\ \sum_i l_i = j}} q_u^{\langle 2\rho, l \rangle}\, m_K\!\bigl(u, \kappa \mapsto f(\mathrm{diag}(\varpi^{l_1},\dots,\varpi^{l_m})\kappa)\bigr).$$
  *Variant* of JPSS non-archimedean Rankin--Selberg Laurent coefficients expressed via Haar averages over the global neighborhood $B_0(k,m)$ rather than an abstract local Haar measure on $K_u$.
- `GeneralLinearForms.GammaMultiplicativity.IsLocalWhittakerType`, `IsCongruenceRightInvariant`, `Tor`, `LPf` (`TwoSidesDefs:12`, `:13`; `FamiliesModelsDefs:10`, `:11`): local Whittaker transformation $w(y g) = \psi_u(c \sum_i y_{i,i+1}) w(g)$, right invariance under the principal congruence subgroup of level $t$, the nonvanishing parameter torus $\mathrm{Tor}(n) = \{\beta \in \mathbb{C}^n : \forall i,\, \beta_i \neq 0\}$, and multivariate Laurent polynomiality on $\mathrm{Tor}(n)$. *Same* classical JPSS local Whittaker and Bernstein--Zelevinsky algebraic-family notions.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.GammaMultiplicativity.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.GammaMultiplicativity.ZerosUnderRotationsNonzero` (`ZerosUnderRotations:14`): if $P, Q \in \mathbb{C}[X] \setminus \{0\}$, $G_1, G_2$ are nonzero entire functions, $q > 1$, and for an infinite set $Z \subset S^1$ each $\zeta \in Z$ admits entire functions $j_\zeta, j'_\zeta$ and constants $c_\zeta, c'_\zeta \neq 0$, $b_\zeta, b'_\zeta$ such that
  $$P(\zeta q^{-s})\, j_\zeta(s)\, G_2(s) = c_\zeta e^{b_\zeta s} Q(\zeta q^{-s})\, G_1(s) \quad\text{and}\quad P(\zeta q^{-s})\, G_2(s) = c'_\zeta e^{b'_\zeta s} j'_\zeta(s)\, Q(\zeta q^{-s})\, G_1(s),$$
  then $\mathrm{ord}_z(P) = \mathrm{ord}_z(Q)$ for every $z \in \mathbb{C}^\times$.
- `GeneralLinearForms.GammaMultiplicativity.{St_Lsf, St_pdiv, IdentityOfEqualOrders}` (`SeriesRationality:24`, `:16`, `:18`): finite-polar Laurent convergence $x^{-K} \sum_{\nu \ge 0} L_c(u,\varpi, w|_{GL_m} \cdot w', \nu - K) x^\nu$ for pairs of congruence-invariant local Whittaker functions of moderate growth, and equivalence between the multiplicativity identity $\Gamma(x) \sim c_0 \prod_{j=1}^n P_j(\lambda/(\beta_j x)) / Q_j(\lambda/(\beta_j x))$ and exact matching of nonzero root-multiplicity differences $\mathrm{ord}_{z^{-1}}(P_\Gamma) - \mathrm{ord}_{z^{-1}}(Q_\Gamma) = \sum_{j=1}^n (\mathrm{ord}_{(z/\beta_j)^{-1}}(Q_j) - \mathrm{ord}_{(z/\beta_j)^{-1}}(P_j))$.

**Uses and used by.** Imports `T515 LocalZetaFunction` (3 edges), `T540 IwahoriForms` (2), `T586 WhittakerRays` (1), `T521 EisensteinSums` (1), `T570 WhittakerExponentBound` (1), `T626 LabelledPrincipalSeries` (1), and `Mathlib`. Imported by `T004 Proofs` (149 edges), `T515` (5), `T494` (2), `T481` (2), `T578 LocalIntertwining` (2), `T650`, `T507`, `T583`, `T570`, `T540`, `T638`, `T563`.

**Results fed.** 28 of its 34 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T494 `AutomorphicForms.GeneralLinear.ArchimedeanConverse` (33 files, 1,020 lines, 215 declarations)

**What it builds.** Formulates the Cogdell--Piatetski-Shapiro converse-theorem engine over totally real number fields $k$, gluing global Whittaker products $W(g) = \prod_{\tau : k \hookrightarrow \mathbb{R}} w_\tau(g_\tau) \cdot \mathrm{sh}(g)$ from archimedean principal-series Whittaker factors $w_\tau$ and unramified spherical Whittaker products $\mathrm{sh}$ outside a finite set of places $S$. Given functional equations and entireness in vertical strips against twisted $\mathrm{GL}_m$ cusp forms ($m = n - 1$), it equates left-unipotent and mirabolic-parabolic Fourier--Whittaker sums (`GluingInvariances`, `GluingEqualContentInvariance`) using strong approximation and primitive-row matrix factorizations (`St_sr`, `St_fac`) to produce congruence-level automorphy on $\mathrm{GL}_{m+1}(\mathbb{A}_k)$.

**Main objects.**

- `GeneralLinearForms.ArchimedeanConverse.IsSphericalWhittakerOff c S a sh`, `WhittakerProduct₂ w sh`, `IsWhittakerModerateUnderCentre c w` (`WhittakerProducts:14`, `:20`, `:21`): unramified finite-place Whittaker product $\mathrm{sh} : \mathrm{GL}_n(\mathbb{A}_k) \to \mathbb{C}$ away from $S$ with Satake parameters $a_u$ bounded by $q_u^{-2} \le |z| \le q_u^2$, its product with real principal-series Whittaker functions $(w_\tau)_{\tau : k \hookrightarrow \mathbb{R}}$, and polynomial central-growth gauge bounds. *Same* classical Cogdell--Piatetski-Shapiro global Whittaker-candidate construction over totally real fields.
- `GeneralLinearForms.ArchimedeanConverse.GluingInvariances T M A B`, `LowerRankTimesMaximalCompact T`, `ZetaIntegralFiniteParts₃` (`Gluing:18`, `:16`; `WhittakerProducts:39`): pair of $K^T$-fixed functions $A, B : \mathrm{GL}_{m+1}(\mathbb{A}_k) \to \mathbb{C}$ agreeing on $\mathrm{GL}_m(\mathbb{A}_k) \cdot \mathrm{GL}_{m+1}(k_\infty)$ where $A$ is left-invariant under the mirabolic congruence subgroup $P_{m+1}(k) \cap \Gamma_T(M)$ and $B$ is left-invariant under last-row unipotent matrices congruent to $I \bmod M$ on $T$, together with factored global-to-archimedean Rankin--Selberg zeta-integral identities against $\mathrm{GL}_m$ test vectors. *Variant* isolating the exact $\mathrm{SL}_2$-type elementary-row generation step over number-field adeles with congruence modulus $M^2$.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.ArchimedeanConverse.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ArchimedeanConverse.{GluingEqualityOnSubset, GluingEqualContentInvariance}` (`Gluing:49`, `:55`): for $m \ge 2$, nonempty $T \subset \mathrm{Pl}(k)$ with $|M_u|_u < 1$ on $T$, any pair $(A, B)$ satisfying `GluingInvariances T M A B` agrees on `LowerRankTimesMaximalCompact T`, and $A(\gamma y) = A(y)$ holds for every $\gamma \in \mathrm{GL}_{m+1}(k)$ congruent to $1 \bmod M^2$ on $T$ whenever $y$ and $\gamma y$ have equal last-row $v$-adic content away from $T$.
- `GeneralLinearForms.ArchimedeanConverse.{CompactSupportZetaIntegralsEntire, ZetaIntegralsNonvanishingTestFunction}` (`CompactSupportIntegrals:11`, `:13`): compactly supported archimedean Godement--Jacquet integrals $Z_{\mathrm{GJ}}^{L/R}(w, \beta, s, g)$ are entire in $s \in \mathbb{C}$, and for any continuous $w \neq 0$ and $s \in \mathbb{C}$ there exist compactly supported Schwartz test functions $\Psi_L, \Psi_R \in \mathcal{S}(M_n(\mathbb{K}))$ with $Z_{\mathrm{GJ}}^L(w, \Psi_L, s, 1) \neq 0$ and $Z_{\mathrm{GJ}}^R(w, \Psi_R, s, 1) \neq 0$.

**Uses and used by.** Imports `T509 ArchimedeanParameters` (5 edges), `T481 ArchimedeanModels` (4), `T507 EigenvectorFromZeros` (4), `T487 GammaMultiplicativity` (2), `T515 LocalZetaFunction` (2), `T521`, `T637`, `T510`, `T505`, `T570`. Imported by `T004 Proofs` (137 edges), `T604 RankinSelbergExplicitLevels` (7), `T618` (2), `T020`, `T609`, `T578`, `T583`, `T645`, `T681`, `T682`, `T509`, `T638`.

**Results fed.** 27 of its 33 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T505 `AutomorphicForms.GeneralLinear.GodementJacquet` (19 files, 876 lines, 211 declarations)

**What it builds.** Defines the local and global Godement--Jacquet matrix zeta-integral framework, adelic matrix heights $\mathrm{hh}(g)$, moderate-growth and band-rapid-decay function spaces, and parabolic constant-term pairing operators $\mathrm{dn}(w, y, e, \Theta)$. In `HeightsConstantTerms`, it formulates how unramified Hecke operators act on constant terms $\mathrm{ct}_i(\Phi)$ along $(i, l)$-parabolic subgroups (`St_sat`), deduces polynomial annihilation of uniformizer translates and multiset Satake divisibility $b \cdot q_v^{-y} \le a$ (`St_pol`, `St_dvd`, `ConstantTermSatakeParameters`), and sets up rank induction for Godement--Jacquet local integrability and spherical square estimates.

**Main objects.**

- `GeneralLinearForms.GodementJacquet.Mx n K`, `muM \mu n l`, `LocalGodementJacquetZeta \mu j \Psi \Phi s g`, `Ent \mu j \Psi \Phi l` (`GodementJacquet.Defs:28`--`:32`): $n \times n$ matrix space `Fin n -> Fin n -> K` with product Haar measure $\mu^{\otimes n l}$, local Godement--Jacquet zeta integral $\int_{M_n(K)} \mathbf{1}_{\mathrm{GL}_n(K)}(x)\, \Phi(g \cdot j(x))\, \Psi(x)\, \|\det x\|^{s - (n+1)/2}\, d\mu_M(x)$, and finite-sum entireness of $l(s) Z_{\mathrm{GJ}}(\Psi, \Phi, s, g)$ for $\mathrm{Re}(s) > \sigma$. *Same* classical Godement--Jacquet (1972) local zeta integral.
- `GeneralLinearForms.GodementJacquet.hh g`, `HasModerateGrowthOfOrder r \Phi`, `IsRapidlyDecreasingOnBands \varphi`, `ct i \Phi`, `dn w y e \Theta` (`HeightsConstantTerms:16`--`:18`, `:25`, `:35`): global adelic height $\mathrm{hh}(g) = (1 + \|g_\infty\| + \|g_\infty^{-1}\|) \prod_v \max(1, \|g_v\|_v, \|g_v^{-1}\|_v)$, moderate growth $\|\Phi(g)\| \le C\, \mathrm{hh}(g)^r$, rapid decay modulo $\mathrm{GL}_n(k)$ on determinant bands $\log|\det g| \in [a,b]$, the $(i, n-i)$-parabolic constant term $\mathrm{ct}_i(\Phi)$, and its pairing $\mathrm{dn}$ against a moderate Hecke vector $e$ on $\mathrm{GL}_i(\mathbb{A}_k)$ over the band $[0, w)$. *Same* classical Borel--Jacquet adelic height, constant term, and Jacquet-module exponent extraction.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.GodementJacquet.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.GodementJacquet.{St_ht, ConvolutionGrowthAndCuspidalDecay}` (`HeightsConstantTerms:45`, `:59`): submultiplicativity, continuity, and archimedean/non-archimedean bounds for the adelic height $\mathrm{hh}$ (`1 \le \mathrm{hh}(g)`, $\mathrm{hh}(g h) \le \mathrm{hh}(g)\mathrm{hh}(h)$), and rapid decay on determinant bands of smoothed cusp forms $\alpha * F$.
- `GeneralLinearForms.GodementJacquet.{St_sat, ConstantTermSatakeParameters}` (`HeightsConstantTerms:78`, `:100`): geometric Mackey coset decomposition of $K_v$-spherical Hecke orbits on $\mathrm{GL}_{i+l}(k_v)$ along the $(i,l)$-parabolic Levi $\mathrm{GL}_i \times \mathrm{GL}_l$ with $q_v^{p_1(l - p_2)}$ volume weights, proving that if $\mathrm{dn}(w, y, e, \Theta) \neq 0$ for a constant-term-like function $\Theta$ with Satake multiset $a$ at $v \notin S$ and cusp-form vector $e$ with Satake multiset $b_v$, then $q_v^{-y} b_v \subseteq a$ as multisets and $\mathrm{dn}(w, y, e, \Theta)$ has Satake multiset $a \setminus q_v^{-y} b_v$.

**Uses and used by.** Imports `T528 ConverseTheoremPreliminaries` (6 edges), `T632 TwistsAndSmoothing` (2), `T635 Group01` (1), `T510 Background` (1). Imported by `T004 Proofs` (148 edges), `T509` (2), `T558` (2), `T516` (2), `T020`, `T573`, `T494`, `T572`, `T586`, `T481`, `T607`, `T593`, `T665` (`Mx` alone is referenced 1,951 times).

**Results fed.** 17 of its 19 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T507 `AutomorphicForms.GeneralLinear.EigenvectorFromZeros` (23 files, 860 lines, 165 declarations)

**What it builds.** Constructs joint spherical Hecke eigenfunctions and automorphic candidates from prescribed Rankin--Selberg Euler-product zeros and Jacobi--Trudi / complete-homogeneous symmetric-function recurrences (`hs`). Given a candidate Satake parameter system whose twisted Rankin--Selberg series against cusp forms satisfy functional equations and prescribed zero conditions, it builds Hecke operator polynomials (`OperatorPolynomialDefs`, `HeckeSeriesDefs`) acting on Whittaker weights along the mirabolic subgroup (`row`, `HasLastRowZeroOffDiagonal`) and extracts a nonzero automorphic joint Hecke eigenvector.

**Main objects.**

- `GeneralLinearForms.EigenvectorFromZeros.hs e m`, `row x`, `HasLastRowZeroOffDiagonal x` (`EigenvectorFromZeros.Defs:10`, `:18`, `:19`): recursive Newton--Wronski formula $h_0 = 1$, $h_{j+1} = \sum_{i < \min(j+1, m)} (-1)^i e_{i+1} h_{j-i}$ expressing complete homogeneous symmetric polynomials $h_j$ in terms of elementary symmetric values $e_1,\dots,e_m$; lower-row unipotent matrix $\mathrm{row}(x) = (\mathrm{col}_m(-x))^{-\top} \in \mathrm{GL}_{m+1}(R)$; and the mirabolic-times-centre condition $x_{m, b} = 0$ for $0 \le b < m$. *Same* classical symmetric-function generating relation $(\sum_{k=0}^m (-1)^k e_k T^k)^{-1} = \sum_{j \ge 0} h_j T^j$ and mirabolic subgroup condition.
- `GeneralLinearForms.EigenvectorFromZeros.AdelicBasicFacts`, `uh`, `CentreMirabolicLocus`, `Dat` (`AdelicBasics:5`; `HeckeSeriesDefs:17`, `:23`, `:29`): bundled foundational adelic/measure-theoretic facts (`AdelicBasicFactsHold`), upper-left embedding `uh : G k m -> G k (m+1)`, and data packages for formal Hecke series over unramified places with prescribed Whittaker growth. *New* library-specific packaging for the zero-to-eigenvector converse step.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures are proved in `T004 Proofs.EigenvectorFromZeros.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.EigenvectorFromZeros.{AdelicBasicFactsHold, St_bas}` (`AdelicBasics:45`, `DataExistence:13`): instantiates the complete `AdelicBasicFacts` bundle over any number field $k$ and establishes existence of test data `Dat` with controlled Whittaker weights and convergent Hecke series whose Rankin--Selberg pairings extract a joint spherical Hecke eigenvector off a finite bad set $S$.

**Uses and used by.** Imports `T521 EisensteinSums` (2 edges), `T586 WhittakerRays` (1), `T487 GammaMultiplicativity` (1), `T637 SatakeSystems` (1), `T540 IwahoriForms` (1). Imported by `T004 Proofs` (146 edges), `T494 ArchimedeanConverse` (4), `T563 SphericalVectors` (2), `T618`, `T540`, `T020`.

**Results fed.** All 20 active modules (out of 23) lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T508 `AutomorphicForms.GeneralLinear.BridgeLanglandsGroup` (8 files, 834 lines, 153 declarations)

**What it builds.** Proves bi-directional equivalence between the concrete Mathlib-based global Langlands group theorem `LocalLanglandsTheory.LanglandsGroup` (built in `T277 Reciprocity.LocalLanglands`) and the self-contained, Mathlib-free first-order formulation `CompletedLFunctionComparison.Claim` (used by `Results.Definitions` / `Challenge` for `cusp_forms_equiv_irreducible_representations`, `functoriality_all_representations`, and `riemann_hypothesis_automorphic_and_sato_tate`). It translates topological groups $Z$, $\overline{\mathbb{Q}}$-closures $\Omega$, Weil--Deligne local embeddings $W_{E_v} \times \mathrm{SU}_2(\mathbb{C}) \to Z$, archimedean Weil elements $(\iota : \mathbb{C}^\times \to Z, j \in Z$ with $j^2 = \iota(-1))$, completed $L$-functions $\Lambda(s,\rho)$ with $\Gamma_{\mathbb{R}}(s) = \pi^{-s/2}\Gamma(s/2)$ factors, root numbers $|\eta| = 1$, functional equations $\Lambda(s) = \eta \overline{\Lambda(1-\bar{s})}$, and critical-line zero locus $\mathrm{Re}(s) = 1/2$ across ring isomorphisms $(C \simeq \mathbb{C}, \Omega \simeq \overline{\mathbb{Q}})$.

**Main objects.**

- `GeneralLinearForms.CompletedLFunctionComparison.IsComplexWithPiAndGamma c`, `IsQbar \Omega`, `Completes q b \mu T N \eta \Lambda` (`BridgeLanglandsGroup.Statement:35`, `:28`, `:38`): extends `IsComplex c` by intrinsic characterizations of $\pi \in (0,4)$ ($e^{\pi i} = -1$) and Euler's Gauss-product limit $\Gamma(s) = \lim_{m \to \infty} m^s m! / \prod_{k=0}^m (s+k)$, characterizes $\overline{\mathbb{Q}}$ as an algebraic closure of $\mathbb{Q}$ in which every element has an integral multiple, and defines completed $L$-functions $\Lambda(s)$ with Euler product $\prod_v \prod_k (1 - b_{v,k,1} q_v^{-b_{v,k,2}/2 - s})^{-1}$ for $\mathrm{Re}(s) > 1$, archimedean shifts $\mu$, pole shifts $i T_k$ ($T_k \in \mathbb{R}$), conductor $N > 0$, root number $|\eta| = 1$, and entire continuation. *Same* classical completed Langlands $L$-function written without external special-function imports.
- `GeneralLinearForms.CompletedLFunctionComparison.Datum C \Omega Z`, `Datum.Laws`, `Datum.IsLanglands`, `Claim` (`BridgeLanglandsGroup.Statement:45`, `:115`, `:129`, `:133`): topological group $Z$ acting openly on $\Omega$ with local Weil homomorphisms $w_p$, commuting $\mathrm{SU}_2(C)$-actions $s_p$, and archimedean Weil subgroup $(\iota, j)$ such that for every number field $(E, \mathbb{A}_E, \kappa : E \hookrightarrow \Omega)$, unitary continuous representations $\rho : Z_E \to \mathrm{U}_n(C)$ correspond bijectively (up to trace) to isobaric lists of cusp forms $Y$ matching unramified Satake parameters, archimedean infinitesimal characters (`Laws.inf`), weight-$0$ Artin finiteness (`Laws.artin`), and completed $L$-functions satisfying the Riemann hypothesis $\Lambda(s) = 0 \implies \mathrm{Re}(s) = 1/2$ (`Laws.equation`). *Same* global Langlands group $\mathcal{L}_{\mathbb{Q}}$ as in Langlands (1979) / Arthur (2002) with explicit local Weil--$\mathrm{SU}_2$ splittings and Grand RH built into `Laws.equation`.

**Main theorems.**

- `GeneralLinearForms.CompletedLFunctionComparison.{claim_of_langlands_group, langlands_group_of_claim}` (`BridgeLanglandsGroup.Implications:7`, `:8`): proves `LocalLanglandsTheory.LanglandsGroup` $\Longleftrightarrow$ `CompletedLFunctionComparison.Claim` by transporting `AdelicTransferComparison.cusps` across `toClaim` and `ofClaim` (`Equivalence:65`).
- `GeneralLinearForms.CompletedLFunctionComparison.of_claim_at` (`BridgeLanglandsGroup.Implications:10`): given any model `(C, \Omega, Z, N)` satisfying `IsComplexWithPiAndGamma` and `IsQbar`, constructs topological/ring isomorphisms $\Psi : C \simeq_{+\cdot} \mathbb{C}$ and $\Theta : \Omega \simeq_{+\cdot} \overline{\mathbb{Q}}$ and a dictionary `Match \Theta k.toDic (ofWords \Theta k.toDic N) N` under which `N.IsLanglands` $\Longleftrightarrow$ `(ofWords \Theta k.toDic N).IsLanglands`.

**Uses and used by.** Imports `T020 NumberFields` (3 edges), `T094 Reciprocity.AllWeights` (3), `T517 BridgeGalois` (2), `T277 Reciprocity.LocalLanglands` (1), `T523 BridgeTransfers` (1). Imported by `T277 Reciprocity.LocalLanglands` (1) and `T020 NumberFields` (1).

**Results fed.** All 8 modules lie in the import closure of 16+ `Results.*` theorems (89 theorems reached across 20 `Results`, directly bridging `T277`/`T020` to `Results` for the global Langlands group, functoriality, and Grand RH + Sato--Tate).

---

### T509 `AutomorphicForms.GeneralLinear.ArchimedeanParameters` (29 files, 833 lines, 140 declarations)

**What it builds.** Formulates the classification, uniqueness, temperedness ($|\mathrm{Re}(\mu)| < 1/2$), and quadratic CM comparison of archimedean Langlands parameters $L : \iota \to \mathrm{List}(\mathbb{Z} \times \mathbb{C})$ attached to cusp forms on $\mathrm{GL}_n(\mathbb{A}_k)$ at real and complex places. Using uniform infinite-place splittings $E_\infty \simeq \mathbb{K}^\iota$ (`UniformInfinitePlaces`, valid for totally real $k$ with $\mathbb{K} = \mathbb{R}$ and totally complex/CM $k$ with $\mathbb{K} = \mathbb{C}$), it links archimedean principal-series Whittaker models to Capelli infinitesimal characters (`RealInfinitesimalCharacterUnique`), proves Rankin--Selberg order-of-vanishing lower bounds in $1/2 \le \mathrm{Re}(s_1) < 1$ at complex places (`RankinSelbergOrderOfVanishing`), and compares real vs.\ CM archimedean parameters via quadratic CM dihedral theta series and base change (`CMComparison`, `QuadraticCMThetaSeriesExponents`).

**Main objects.**

- `GeneralLinearForms.ArchimedeanParameters.UniformInfinitePlaces k \mathbb{K} \iota`, `IsClosedInvariantFormSpace f M \mathcal{U}`, `HasPrincipalSeriesWhittakerModel \mu A c L \mathcal{U}`, `IsArchimedeanParameterList \mu A f L` (`ArchimedeanParameters.Defs:11`, `:30`, `:39`, `:42`): continuous ring isomorphism $E_\infty \simeq \mathbb{K}^\iota$ compatible with the additive character $\psi_\infty$ and norm, closed $G_\infty$-invariant level-$M$ subspaces of `AdelicBoundedContinuous k f.n`, factorized principal-series Whittaker realization of $\mathcal{U}^\infty$, and the archimedean parameter relation requiring weak Godement--Jacquet functional equations `GG \mu (jA A i) (L i) v` plus holomorphic/antiholomorphic infinitesimal characters $(r_A(L_i), r_B(L_i))$ on smooth vectors. *Variant* unifying $\mathbb{R}$ and $\mathbb{C}$ infinite places for pure-signature (totally real or totally complex/CM) fields before descending to arbitrary number fields via transfers.
- `GeneralLinearForms.ArchimedeanParameters.ComplexPlaceParameterProperties A \mu \Phi` (`ArchimedeanParameters.Statement:32`): axiomatizes the canonical complex-place parameter map $\Phi : \mathrm{Form}(k) \to \iota \to \mathrm{Multiset}(\mathbb{Z} \times \mathbb{C})$ satisfying class invariance, cardinality $f.n$, Selberg/Ramanujan archimedean bound $|\mathrm{Re}(x_2)| < 1/2$, unlinkedness ($\neg\mathrm{IsLinkedBelow}_{\mathbb{C}}$), unitary conjugate symmetry $(m, s) \mapsto (m, -\bar{s})$, contragredient negation, determinant sum, character twist additivity, and principal-series Whittaker realization. *Same* classical Vogan/Knapp unitary generic parameter classification for $\mathrm{GL}_n(\mathbb{C})$ combined with archimedean Ramanujan--Selberg temperedness $|\mathrm{Re}(s)| < 1/2$ (strengthened to $\mathrm{Re}(s) = 0$ once full functoriality/temperedness closes).

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.ArchimedeanParameters.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ArchimedeanParameters.{ComplexPlaceParametersExist, RankinSelbergOrderOfVanishing}` (`ArchimedeanParameters.Statement:43`, `:44`): existence of $\Phi$ satisfying `ComplexPlaceParameterProperties` over any totally complex number field $k$, and the lower bound
  $$\sum_{w \in \iota} \mathrm{mult}_{(0, -s_1)}\bigl(\Phi(c, w) \boxplus \Phi(d, w)\bigr) \le \mathrm{ord}_{s = s_1} H(s)$$
  for $1/2 \le \mathrm{Re}(s_1) < 1$ whenever $H(s)/(s - 1 - iu)$ represents the partial Rankin--Selberg $L$-function $L^S(s, c \times d)$.
- `GeneralLinearForms.ArchimedeanParameters.{InductionPlaceByPlaceComparison, St_ab}` (`CMComparison:31`, `:39`): for a quadratic CM extension $K/F$ of a totally real field $F$, matches the real archimedean parameters of an automorphic induction $Y = \mathrm{Ind}_K^F(e)$ place-by-place along $\pi : \mathrm{Hom}(F,\mathbb{R}) \simeq \mathrm{Pl}_\infty(K)$ with $r_A(L'_{\pi(\tau)}) + r_B(L'_{\pi(\tau)})$, and proves unitarity and archimedean parameter matching for the quadratic base change $D = \mathrm{BC}_{K/F}(f)$.

**Uses and used by.** Imports `T481 ArchimedeanModels` (5 edges), `T516 ArchimedeanRankinSelberg` (3), `T505 GodementJacquet` (2), `T586 WhittakerRays` (2), `T570`, `T521`, `T572`, `T529`, `T551`, `T539`, `T510`, `T661`, `T494`. Imported by `T004 Proofs` (111 edges), `T494` (5), `T481` (4), `T638 ComplexPlaces` (3), `T563` (2), `T642` (2), `T521`, `T557`, `T593`, `T578`, `T583`.

**Results fed.** 18 of its 29 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T510 `AutomorphicForms.GeneralLinear.Background` (39 files, 821 lines, 152 declarations)

**What it builds.** Provides the central algebraic and analytic vocabulary (`GeneralLinearForms.SatakeSystemBackground` and `ClassicalForms`) for formal Satake parameter systems `Sys k := Pl k -> Multiset \mathbb{C}`, abstract cusp-form theories `CuspFormTheory`, closed tensor-product families `ClosedCuspFamily`, biquadratic lifting towers `Tower F` ($F \subset K_2 \subset K_4$), Asai $L$-factors, Satake exponent heights `ht v z`, and the top-level implication interfaces (`LastThm`, `LastBd`, `LastLap`, `LastCl1`) proved in `T004` and assembled in `T360 EveryPlace`.

**Main objects.**

- `GeneralLinearForms.SatakeSystemBackground.Sys k`, `CuspFormTheory`, `satakeSystemTheory`, `ClosedCuspFamily \Theta S` (`Background.Defs:10`, `:13`, `:15`, `:147`): Satake parameter assignments $a : \mathrm{Pl}(k) \to \mathrm{Multiset}(\mathbb{C})$, abstract predicates $\Theta.\mathrm{Cusp}(S, a)$ instantiated by `satakeSystemTheory := <fun S a => \exists f, Par f S a>`, and countable families $B \to \mathrm{Sys}(F)$ closed under unit `one`, conjugate `cj`, determinant `det`, and real-shifted isobaric tensor decompositions `Terms S (sys c) (sys d)`. *New* axiomatic Tannakian/Satake semiring interface allowing analytic number-theoretic pole-counting arguments (`EulerProductPoles`, `IsobaricUniqueness`, `SelbergClass`) to run polymorphically over any $\Theta$ satisfying `CuspFormTheory.Ok` (Rankin--Selberg simple poles `G3` + Jacquet--Shalika unitarity `CuspClosureRules`).
- `GeneralLinearForms.SatakeSystemBackground.ht`, `res`, `asP`, `Tower F` (`SatakeExponents:11`; `Background.Defs:48`, `:19`, `:116`): local Satake logarithmic height $\mathrm{ht}_v(z) = \log|z| / \log q_v$, formal base change $\mathrm{res}_{k'/k}(a)(w) = \{z^{f(w/v)} : z \in a(v)\}$, twisted Asai parameter multiset $\mathrm{asP}(a, x, y) = x \cdot \mathrm{Sym}^2(a) + y \cdot \bigwedge^2(a)$, and unramified-at-infinity quadratic-over-quadratic field towers $F \subset K_2 \subset K_4$. *Same* classical Satake operations and Asai/tensor parameters packaged as formal multiset operations.
- `NumberField.TrivialFieldCondition k` (`Background.TrivialFieldClass:5`): *Definitions, not names note:* despite its name, `class TrivialFieldCondition (k : Type) [Field k] [NumberField k] : Prop` has a single field `h : True` and a universal instance `⟨trivial⟩` on line 8 for every number field $k$ (referenced 305 times across downstream statement signatures as a vestigial typeclass placeholder where an earlier field restriction was removed).

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs` and wired in `T360 EveryPlace`.)*

- `GeneralLinearForms.SatakeSystemBackground.{JacquetShalikaSatakeUnitarity, RankinSelbergContinuation}` (`Background.Statement:12`, `:15`): for any cusp form $f$ over $k$ with Satake multiset $a$ at $v$, $\bar{a}^{-1} = a$ and $|z|^2 < q_v$ for all $z \in a$; and for any two cusp forms $(f, a)$, $(g, b)$ off $S$, the partial Rankin--Selberg Euler product $L^S(s, a \otimes b^{-1})$ extends to $H(s)/(s - 1 - iu)^\varepsilon$ ($\varepsilon \in \{0,1\}$) with $H$ holomorphic on $\mathrm{Re}(s) > 0$ and nonvanishing on $\mathrm{Re}(s) \ge 1$, having a pole at $1 + iu$ iff $b_v = q_v^{-iu} a_v$ for all $v \notin S$.
- `GeneralLinearForms.SatakeSystemBackground.LastThm` (`Background.WeakLiftConsequences:11`): master assembly implication deducing everywhere-temperedness (`f.Tempered`), base change `BaseChangeExists k K`, automorphic induction `C1 k K`, and Rankin--Selberg products `C2 k` over all number fields $k, K$ from `LiftsAndProducts`, `AllWeakTransfers`, `HalfIntegralExponents`, and `ExponentsAdd`.

**Uses and used by.** Imports `T583 WeakTransferTowers` (2 edges), `T610 DirichletAnalysis` (1), `T360 EveryPlace` (1). Imported across 30+ `AutomorphicForms` topics (`T004` 7, `T360` 5, `T583` 4, `T637` 4, `T519` 3, `T639` 3, `T558` 2, `T570` 2, `T557` 2, `T586` 2, `T521` 2, `T641` 2, `T631` 2, `T563` 2, etc.; `Sys` is referenced 1,843 times and `ht` 1,407 times).

**Results fed.** **Directly named in 17 `Results.*` proofs** (`words`, `cusp_forms_are_covers`, `ramanujan_selberg`, `riemann_hypothesis_standard_and_pairs`, `base_change_induction_strong_artin`, `purity_and_riemann_hypothesis`, `cusp_forms_equiv_irreducible_representations`, `galois_to_automorphic`, `riemann_hypothesis_automorphic_and_sato_tate`, `automorphic_to_galois`, `arithmetic_representations_de_rham`, `weight_monodromy_theorem`, `artin_type_implies_artin`, `weights_zero_one_iff_abelian_varieties`, `hasse_weil_smooth_proper`, `section_conjecture_theorem`, `arthurForm`), and all 39 modules lie in the closure of 19+ `Results` theorems.

---

### T515 `AutomorphicForms.GeneralLinear.LocalZetaFunction` (28 files, 775 lines, 205 declarations)

**What it builds.** Formulates the non-archimedean local Godement--Jacquet theory at every finite place $v \in \mathrm{Pl}(k)$: principal congruence subgroups $K_v(t)$, locally constant compactly supported matrix test functions $\mathcal{S}(M_n(k_v))$, matrix ball indicators and their local Fourier transforms (`BallIndicatorTransform`), truncated trace characters, Eisenstein open-cell induced models (`AutomorphicModels`), and the local functional equation and rational-function in $q_v^{-s}$ structure of $Z_v(\Psi, \varphi, s)$ (`ZetaIntegralAtPlace`, `RationalFunction`, `LocalFunctionalEquation`).

**Main objects.**

- `GeneralLinearForms.LocalZetaFunction.PrincipalCongruenceSubgroup₉ v n t`, `HasLevelAlong v j t \Phi`, `Chr \chi \rho` (`LocalZetaFunction.Defs:12`, `:13`, `:15`): principal congruence subgroup $\{\kappa \in \mathrm{GL}_n(\mathcal{O}_{k_v}) : \max_{a,b} |(\kappa - I)_{a,b}|_v \le |t|_v\}$, right invariance along a homomorphism $j : \mathrm{GL}_n(k_v) \to H$, and non-archimedean additive character conductor specification ($\chi \equiv 1$ on $\{|x|_v \le \rho\}$ and nontrivial on $\{|x|_v \le r\}$ for every $r > \rho$). *Same* classical non-archimedean congruence level and additive-character conductor.
- `GeneralLinearForms.LocalZetaFunction.restrictToDetValuation v e \Psi`, `LocalMatrixIntegral \mu j \Psi \Phi g` (`LocalZetaFunction.Defs:23`, `:24`): indicator slice of $\Psi \in \mathcal{S}(M_n(k_v))$ on $\{x \in M_n(k_v) : v(\det x) = e\}$ and the fixed-valuation matrix integral $\int_{M_n(k_v)} \Phi(g \cdot j(x))\, \Psi_e(x)\, d\mu_M(x)$ whose formal Laurent series in $q_v^{-s}$ expands the local Godement--Jacquet zeta integral. *Same* classical Godement--Jacquet fixed-determinant-valuation shell decomposition.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.LocalZetaFunction.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.LocalZetaFunction.{St_side, GlobalFunctionalEquationSimpleVector}` (`ZetaIntegralAtPlace:15`, `:24`): for a "simple vector" $\varphi$ of level $M$ in the cuspidal class of $f$ ($|M_v|_v < 1$) and any $K_v(M_v)$-bi-invariant matrix test function $\Psi \in \mathcal{S}(M_n(k_v))$, factors the global matrix-coefficient zeta integral at $v$ out of the away-from-$v$ integral and deduces an entire function $Z(s)$ satisfying
  $$Z(s) = \Bigl(\sum_{e \in \mathbb{Z}} \zeta^e q_{e,v,n}(s)\, \mathrm{tc}_v(\mu, \Psi, \varphi, e)\Bigr) \mathcal{A}(s), \qquad Z(1 - s) = \overline{\Bigl(\sum_{e \in \mathbb{Z}} \zeta^e q_{e,v,n}(\bar{s})\, \mathrm{tc}_v(\mu, \widehat{\Psi}^*, \varphi, e)\Bigr)}\, \mathcal{B}(s)$$
  with $\mathcal{A}(s_0) \neq 0$, forcing rationality in $q_v^{-s}$ and the local Godement--Jacquet functional equation at $v$.
- `GeneralLinearForms.LocalZetaFunction.{EisensteinSeriesIsModel, ModelFromIwahoriExponents}` (`AutomorphicModels:15`, `:30`): realizes principal-series local induced models `IsInducedModelOf v (chX v \xi \beta) \Phi F` globally inside automorphic Eisenstein series and Iwahori-fixed cusp-form classes so local $\gamma$-factors of arbitrary principal series can be computed via global functional equations.

**Uses and used by.** Imports `T487 GammaMultiplicativity` (5 edges), `T521 EisensteinSums` (2), `T540 IwahoriForms` (2), `T607 ClassAdmissibility` (2), `T570`, `T586`, `T603 MatrixZetaIntegrals`. Imported by `T004 Proofs` (184 edges), `T487` (3), `T494` (2), `T578`, `T642`, `T601`, `T550`, `T621`, `T626`.

**Results fed.** 26 of its 28 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T516 `AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg` (20 files, 723 lines, 170 declarations)

**What it builds.** Formulates Jacquet's archimedean $\mathrm{GL}_n \times \mathrm{GL}_r$ ($r < n$, in particular $r = n - 1$) local Rankin--Selberg theory over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$: Mellin-kernel weak functional equations `FEa` / `GG`, parabolic induction and descent of `GG` along $(i, l)$-block Levi subgroups (`St_up`, `St_dn`), triangular Bruhat unfolding for principal series with strictly decreasing real parts (`WeakRankinSelbergForDecreasing`), holomorphic continuation across all principal-series exponents (`WeakRankinSelbergIdentity`), and meromorphic/entire continuation of archimedean Rankin--Selberg zeta integrals normalized by Gaussian-weighted $\Gamma_{\mathbb{R}} / \Gamma_{\mathbb{C}}$ products (`St_P5`, `RealBlockRankinSelbergContinuation`).

**Main objects.**

- `GeneralLinearForms.ArchimedeanRankinSelberg.hi u`, `lo v`, `FEa \mu j k_L k_R w a \Psi g` (`ArchimedeanRankinSelberg.Statement:12`, `:15`, `:19`): upper and lower off-diagonal block unipotent matrices $\bigl(\begin{smallmatrix} I_i & u \\ 0 & I_l \end{smallmatrix}\bigr), \bigl(\begin{smallmatrix} I_i & 0 \\ v & I_l \end{smallmatrix}\bigr) \in \mathrm{GL}_{i+l}(\mathbb{K})$ and the Mellin-convolved local Godement--Jacquet equation equating $\int_{\mathrm{GL}_n(\mathbb{K})} \Psi(x) w(g j(x)) k_L(a\det x) |\det x|_{\mathbb{K}}^{(n-1)/2} d^\times x$ with $\int_{\mathrm{GL}_n(\mathbb{K})} \widehat{\Psi}(y) w(g j(y^{-1})) k_R(a/\det y) |\det y|_{\mathbb{K}}^{(n+1)/2} d^\times y$. *Variant* of the archimedean Godement--Jacquet functional equation written on rapid-decay multiplicative kernels $(k_L, k_R)$ on $\mathbb{K}^\times$ before Mellin inversion, avoiding distribution-theoretic principal-value poles in intermediate rank inductions!
- `GeneralLinearForms.ArchimedeanRankinSelberg.pr`, `bL`, `dualParameter` (`ArchimedeanRankinSelberg.Statement:56`--`:58`): expands a discrete-series / $\mathrm{GL}_2(\mathbb{R})$-block parameter $(k, \mu) \in \mathbb{Z} \times \mathbb{C}$ into the induced principal-series pair $[(|k|+1, \mu - |k|/2),\, (0, \mu + |k|/2)]$ (`bL` for lists), so real discrete-series blocks embed into normalized principal-series Whittaker spaces. *Same* classical Knapp $\mathrm{GL}_2(\mathbb{R}) \hookrightarrow \mathrm{Ind}_B^{\mathrm{GL}_2(\mathbb{R})}$ principal-series embedding.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.ArchimedeanRankinSelberg.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ArchimedeanRankinSelberg.{PrincipalSeriesWeakEquation₂, St_P5}` (`ArchimedeanRankinSelberg.Statement:29`, `:49`): every normalized principal-series vector $f \in \mathrm{Ind}_B^{\mathrm{GL}_n(\mathbb{K})}(L)$ and its Jacquet Whittaker function $W_f = \mathrm{Wf}_{\mu, c, L}(f)$ satisfy `GG \mu id L`, and for any $r < n$, any gauge-bounded Whittaker function $W$ on $\mathrm{GL}_n(\mathbb{K})$ satisfying `GG \mu id \beta W`, and any $f \in \mathrm{Ind}_B^{\mathrm{GL}_r(\mathbb{K})}(X)$, there exists an entire function $E(s)$ bounded in vertical strips such that for $\mathrm{Re}(s) > \sigma$:
  $$Z_{\mathrm{arch}}(W, W_{-1, X}(f), s) \cdot \Gamma_{\mathrm{Gauss}, L}^{\mathbb{K}}(\beta \boxplus X, s) = E(s), \qquad Z_{\mathrm{arch}}^{\mathrm{dual}}(W, W_{-1, X}(f), -s) \cdot \varepsilon_{\mathbb{K}, n}(X) \cdot \Gamma_{\mathrm{Gauss}, R}^{\mathbb{K}}(\beta \boxplus X, -s) = E(-s).$$
- `GeneralLinearForms.ArchimedeanRankinSelberg.RealBlockRankinSelbergContinuation` (`Statement:61`): specializes `St_P5` to $\mathbb{K} = \mathbb{R}$, $n = r + 1$, replacing the Gaussian-regularized $\Gamma_{\mathbb{R}}$-product on even-rank block parameters `bL L` twisted by tempered $X$ ($|\mathrm{Re}(x_2)| < 1/2$) with the exact classical $\Gamma_{\mathbb{C}}$-product $L_\infty(s, L \times p)^{-1} = \mathrm{rg}(l_R(t_R(L, p)), s)$ via `St_gam`.

**Uses and used by.** Imports `T529 JacquetFunctionals` (4 edges), `T539 ArchimedeanWhittakerIntegrals` (3), `T505 GodementJacquet` (2), `T572 ArchimedeanWhittaker` (1). Imported by `T004 Proofs` (120 edges), `T509` (3), `T529` (2), `T563` (2), `T557`, `T681`, `T682`, `T539`, `T481`, `T604`.

**Results fed.** 15 of its 20 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T517 `AutomorphicForms.GeneralLinear.BridgeGalois` (9 files, 715 lines, 73 declarations)

**What it builds.** Proves bi-directional equivalence between the Mathlib-based automorphic-to-Galois existence statement `ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F` (from `T094 Reciprocity.AllWeights` and `T112 UnramifiedPlaces`) and the self-contained `Ops`-based statement `InfinitesimalCharacterComparison.Claim`. Its core technical work (`CapelliDeterminant`, `InfinitePlaces`, `SmoothFunctions`, `InfinitesimalCharacterComparison`) translates real Fréchet derivatives `HasFDerivAt` and `RamanujanSelberg.SmoothAt` / `HasInfinitesimalCharacter` at archimedean places of a number field $E$ into first-order topological-ring difference quotients `HasDer` and Capelli-determinant eigenvalue equations `Algebraic \varepsilon i f x`.

**Main objects.**

- `GeneralLinearForms.InfinitesimalCharacterComparison.Inf`, `Unramified`, `Algebraic`, `Claim` (`InfinitesimalCharacters:37`--`:39`; `BridgeGalois.Statement:7`): Mathlib-free predicates on an abstract cusp form $f : \mathrm{Form}(C, \iota)$ over an `IsAdeles b \iota \varepsilon` model asserting cofinite Satake unramifiedness, archimedean smoothness and Capelli infinitesimal character at every embedding $\tau : E \hookrightarrow C$, integrality/algebraicity of the shifted weight parameter $x \in \mathbb{R}$, and existence of a compatible $\ell$-adic Galois representation `HasRep \kappa \varepsilon f \ell A` for every prime $\ell$ and algebraic closure $\kappa : E \hookrightarrow \Omega$. *Same* classical Clozel $L$-algebraic cusp-form condition and $\ell$-adic Galois representation attachment, formulated purely in the `Ops` signature.

**Main theorems.**

- `GeneralLinearForms.InfinitesimalCharacterComparison.{der_down, isReal_iff, unramified_iff, algebraic_iff}` (`CapelliDeterminant:119`, `:43`; `Equivalence:17`, `:32`): under topological ring isomorphisms $\Psi : C \simeq_{+\cdot} \mathbb{C}$ and $\Phi : T \simeq_{+\cdot} \mathbb{A}_E$, identifies `HasDer` with `HasFDerivAt` along each real or complex completion $\mathrm{GL}_n(\mathbb{K}) \hookrightarrow \mathrm{GL}_n(\mathbb{A}_E)$, `IsReal x` with $x \in \Psi^{-1}(\mathbb{R})$, `Unramified \varepsilon f` with cofinite `RamanujanSelberg.Sat`, and `Algebraic \varepsilon i f x` with Clozel's $L$-algebraicity condition on `HasInfinitesimalCharacter`.
- `GeneralLinearForms.InfinitesimalCharacterComparison.{claim_of_algebraic_forms_have_representations, ofClaim}` (`Implications:8`, `Equivalence:46`): proves `(\forall F, AlgebraicFormsHaveRepresentations F)` $\Longleftrightarrow$ `InfinitesimalCharacterComparison.Claim`.

**Uses and used by.** Imports `T523 BridgeTransfers` (4 edges) and `T094 Reciprocity.AllWeights` (4). Imported by `T094 Reciprocity.AllWeights` (5), `T508 BridgeLanglandsGroup` (2), `T020 NumberFields` (1), and `T021 Results` (1).

**Results fed.** All 9 modules lie in the import closure of 16+ `Results.*` theorems (45 theorems reached across 20 `Results`, directly bridging `T094`/`T112` into `T020`, `T508`, and `Results`).

---

### T519 `AutomorphicForms.GeneralLinear.InducedSystems` (10 files, 676 lines, 56 declarations)

**What it builds.** Proves the algebraic-number-theoretic identities for formal automorphic induction `ind` and formal base change `res` of Satake parameter systems across towers of number fields $k \subseteq M \subseteq K$, degree-$1$ field extensions $[K : k] = 1$, and cyclotomic inertia subgroups. Specifically, it shows that expanding each root $z \in c(w)$ into its $f(w/v)$-th complex roots (`Polynomial.nthRoots`) composes transitively in field towers $k \subseteq M \subseteq K$ (`towerTransitivity_holds`), preserves Euler-factor polynomials, and transports `satakeSystemTheory.Cusp` bijectively across any $k$-algebra $K$ of dimension $1$ (`s_DegreeOneExtensions_St_iso`).

**Main objects.**

- `GeneralLinearForms.TowerSystems.fd k w`, `ed k w`, `ind k c`, `LawAt \Theta S S'` (`InducedSystems.Defs:15`--`:17`, `:21`): relative inertia degree $f(w/v)$ and ramification index $e(w/v)$ of $w \in \mathrm{Pl}(K)$ over $\mathcal{O}_k$; formal automorphic induction
  $$\mathrm{ind}_{K/k}(c)(v) = \sum_{w \mid v} \mathrm{bind}_{z \in c(w)} \{ \zeta \in \mathbb{C} : \zeta^{f(w/v)} = z \}$$
  as a multiset of cardinality $[K:k] \cdot n$ at unramified places $v$; and the combined weak base-change and weak automorphic-induction law `LawAt` for an abstract `CuspFormTheory` $\Theta$. *Same* classical unramified Mackey/Shapiro formula for $L(s, \mathrm{Ind}_K^k \Pi) = L(s, \Pi)$ on Satake parameters (`\prod_{\zeta^f = z} (1 - \zeta X) = 1 - z X^f`).

**Main theorems.**

- `GeneralLinearForms.InducedSystems.towerTransitivity_holds` (`InducedSystems.Main:184`, proving `TowerTransitivity₂` via `InducedSystemsInTowers.main`): for any tower of number fields $k \subseteq M \subseteq K$, every place $w \in \mathrm{Pl}(K)$ satisfies $(w|_{\mathcal{O}_M})|_{\mathcal{O}_k} = w|_{\mathcal{O}_k}$ and $f(w/k) = f(w/M) f((w|_{\mathcal{O}_M})/k)$, formal base change satisfies $\mathrm{res}_{K/M}(\mathrm{res}_{M/k}(a)) = \mathrm{res}_{K/k}(a)$, and formal induction satisfies $\mathrm{ind}_{M/k}(\mathrm{ind}_{K/M}(c)) = \mathrm{ind}_{K/k}(c)$.
- `GeneralLinearForms.InducedSystems.s_DegreeOneExtensions_St_iso` (`InducedSystems.Main:196`, proving `DegreeOneExtensions.St_iso`): if $\dim_k K = 1$ and $\mathrm{Over}(S, S')$, then $\mathrm{satakeSystemTheory.Cusp}(S, a) \iff \mathrm{satakeSystemTheory.Cusp}(S', \mathrm{res}_{K/k}(a))$.
- `GeneralLinearForms.Proofs₂.CyclotomicInertiaOrder.{card_inertia_eq_ramificationIdx₂, int_root}` (`RootsOfUnityInertia:35`, `:42`): proves $|I(w/v)| = e(w/v)$ for Galois extensions of number fields and integrality/order relations for roots of unity under inertia reduction.

**Uses and used by.** Imports `T004 Proofs` (170 edges), `T510 Background` (3), `T635 Group01` (2), `T634 IsobaricUniqueness` (1), `T661`, `T608`, `T651`. Imported by `T004 Proofs` (4), `T542 AllFields` (1), `T020 NumberFields` (1), `T583 WeakTransferTowers` (1).

**Results fed.** All 10 modules lie in the import closure of 16+ `Results.*` theorems (41 theorems reached across **23 of 24** traceable `Results.*` theorems).

---

### T521 `AutomorphicForms.GeneralLinear.EisensteinSums` (19 files, 651 lines, 146 declarations)

**What it builds.** Formulates parabolic Eisenstein series $\mathrm{eis}(\mathrm{sec}_z)$ on $\mathrm{GL}_{i+l}(\mathbb{A}_k)$ built from adapted big-Bruhat-cell sections (`BigCellSection`) and computes their generic Whittaker coefficients (`WhittakerCoefficient`, `FourierWhittakerExpansion`) on vertical lines $\mathrm{Re}(z) = R \gg 0$ (`RightVerticalLineSeries`, `ThreeLinesBanachRepresentations`). By unfolding the $(i, l)$-parabolic Poincaré sum over the big Bruhat cell $P_{i,l} w_{i,l} N_{l,i}$ and applying adelic Poisson summation on blocks, it constructs moderate-growth automorphic functions `AA c S (a + b) \Theta` realizing the formal sum $a + b$ of two Satake parameter systems (`FunctionForSumOfSystems` in `T586`).

**Main objects.**

- `GeneralLinearForms.EisensteinSums.wb i l`, `BigCellDecomposition₂ k i l`, `sec S M b \Phi \Phi' z`, `eis f` (`BigCellSection:14`, `:19`, `:31`, `:36`): block Weyl reversal permutation $w_{i,l} \in \mathrm{GL}_{i+l}(R)$, big-cell factorization $g = u \cdot \mathrm{diag}(a, d) \cdot w_{i,l} \cdot u_x \cdot \kappa$ adapted to a finite place set $S$, induced big-cell section $\mathrm{sec}(g) = \exp(((l \log|\det a| - i \log|\det d|)/2) - z \log|\det d|)\, \Phi(a)\, \Phi'(d)\, \rho_{S,M,b}(x)$ supported on the open Bruhat cell, and the parabolic Eisenstein series $\mathrm{eis}(f)(g) = \sum_{\gamma \in P_{i,l}(k) \backslash \mathrm{GL}_{i+l}(k)} f(\gamma g)$. *Variant* of Langlands parabolic Eisenstein series using compactly supported open-Bruhat-cell sections (à la Jacquet--Shalika) so all non-open Bruhat cells vanish when $g_v \in N_v$ for $v \in S$ (`St_big`)!

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.EisensteinSums.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.EisensteinSums.{BigCellFactorsUnique, BigCellSectionWellDefined, BigCellSectionLevel}` (`BigCellSection:46`, `:52`, `:59`): uniqueness of the algebraic big-Bruhat-cell factorization $u \cdot \mathrm{diag}(a,d) \cdot w_{i,l} \cdot u_x$ over any commutative ring $R$, well-definedness of `sec S M b \Phi \Phi' z` on $S$-adapted decompositions, and congruence level $M^2$ when $\Phi, \Phi'$ have level $M$.
- `GeneralLinearForms.EisensteinSums.{St_big, BigCellUnfolding₃, St_line}` (`FourierWhittakerExpansion:33`, `:38`, `:56`): when $S \neq \emptyset$ and $g_v$ is upper unipotent for all $v \in S$, only the big Bruhat cell contributes to $\mathrm{eis}(\mathrm{sec}_z)(g) = \sum_{\xi \in M_{l \times i}(k)} \mathrm{sec}_z(w_{i,l} u_\xi g)$; its $c$-Whittaker coefficient unfolds to an adelic block integral factoring into a convergent arithmetic ratio $c_F(z)$ ($|c_F(z) - 1| \le 1/2$ for $\mathrm{Re}(z) \ge R_0$) times an archimedean holomorphic Whittaker family $w_F(z)$, yielding a vertical-line family of automorphic realizations of $a + b$.

**Uses and used by.** Imports `T510 Background` (2 edges), `T557 ProductsFromTransfers` (2), `T481 ArchimedeanModels` (2), `T586 WhittakerRays` (2), `T583`, `T550`, `T638`, `T509`, `T695`, `T678`, `T641`, and `Mathlib`. Imported by `T004 Proofs` (89 edges), `T507` (2), `T550` (2), `T515` (2), `T645`, `T597`, `T604`, `T487`, `T642`, `T668`, `T494`, `T509`.

**Results fed.** 16 of its 19 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T523 `AutomorphicForms.GeneralLinear.BridgeTransfers` (6 files, 614 lines, 75 declarations)

**What it builds.** Defines and bridges the library's master cross-folder functoriality transfer interface `AdelicTransferComparison.Transfers` (referenced 176 times across `AutomorphicForms.NumberFields`, `Results`, `UnramifiedPlaces`, `Reciprocity`, `Motives`, and `GaussianModel`). Building on `T470 BridgeRamanujan`, it defines real-shifted isobaric sums (`Sum` with `IsPower` characters $z \mapsto (\mathrm{Re}\, z)^{-x}$), Rankin--Selberg products (`Products`), automorphic induction (`Induction`), and base change (`BaseChange`) purely in the `Ops`/`IsAdeles`/`IsComplex` language, and proves equivalence between `Transfers` and the Mathlib-based statements `(ProductsExactOff S, WeakInduction k K, WeakBaseChange k K)` (`equiv`, `toBoth`, `ofTransfers`).

**Main objects.**

- `GeneralLinearForms.AdelicTransferComparison.Form C \iota`, `Products C \iota \varepsilon`, `Induction C \sigma \iota \varepsilon \iota' \varepsilon'`, `BaseChange C \sigma \iota \varepsilon \iota' \varepsilon'`, `Transfers` (`BridgeTransfers.Statement:26`, `:39`, `:43`, `:46`, `:53`): `Ops`-based cusp forms (`IsCusp \iota \varphi`), existence of an `Ops`-based real-shifted isobaric sum $Y$ whose characteristic polynomial at every good place $e$ is $\prod_{i,j} (X - \alpha_i \beta_j)$ (`Products`), $\prod_i \prod_j (X^{m_i} - \beta_{i,j})$ across places $e'_i \mid e$ of relative degree $m_i$ (`Induction`), or $\prod_i (X - \alpha_i^m)$ at $e' \mid e$ of relative degree $m$ (`BaseChange`), universally quantified over all `IsComplex` and `IsAdeles` models (`Transfers`). *New* Mathlib-free cross-folder contract decoupling the proof of $\mathrm{GL}_n$ transfers in `Functoriality` / `GaussianModel` / `AutomorphicForms` from consumers in `Reciprocity`, `Motives`, and `Results`.

**Main theorems.**

- `GeneralLinearForms.AdelicTransferComparison.{cusps, equiv}` (`WeakTransfers:12`; `Equivalence:156`): constructs the Haar-measure and cuspidality witness `cusps : Cusps` from `T004` + `T470` and proves `Transfers` $\Longleftrightarrow$ `AllThreeTransfers` (exact Rankin--Selberg products off bad sets + cofinite automorphic induction + unramified base change over all number fields $k \subseteq K$).
- `GeneralLinearForms.AdelicTransferComparison.{toBoth, ofTransfers}` (`WeakTransfers:26`; `Equivalence:119`): deduces `LiftsAndProducts \land AllWeakTransfers` (3-step base-change towers + exact products + weak induction/base change for all $k \subseteq K$) from `Transfers`, and conversely constructs `Transfers` from Mathlib-based product/induction/base-change theorems.

**Uses and used by.** Imports `T004 Proofs` (4 edges), `T470 BridgeRamanujan` (3), `T360 EveryPlace` (2). Imported by `T020 NumberFields` (7 edges), `T094 Reciprocity.AllWeights` (5), `T517 BridgeGalois` (4), `T508 BridgeLanglandsGroup` (1), and `T112 UnramifiedPlaces` (1).

**Results fed.** All 6 modules lie in the import closure of 16+ `Results.*` theorems (45 theorems reached across 21 `Results`; `Transfers` is referenced 24 times directly in `Results/`).

---

### T528 `AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries` (10 files, 573 lines, 157 declarations)

**What it builds.** Assembles the foundational analytic and representation-theoretic inputs required before running the Cogdell--Piatetski-Shapiro and simple-supercuspidal converse theorems: (1) `CuspFormCompleteness` (Hilbert--Schmidt spectral completeness of pure $K_\infty$-finite spherical Hecke eigenforms `Pure` in $L^2$ of determinant-band slices `mu0 k m` via Godement $L^\infty \leftarrow L^1$ convolution bounds), (2) `SimpleSupercuspidalTypes` (Gross--Reeder / Knightly--Li simple supercuspidal types $(J_v, \chi_v, g_v)$ of conductor $\mathfrak{p}_v$ on $\mathrm{GL}_m(k_v)$ forcing cuspidality of any $J_v$-equivariant automorphic function `SimpleTypeAutomorphicCuspidal`), and (3) `WhittakerSumBounds` / `UnfoldingMellinInversion` (polynomial majorants and Bohr almost-periodic linear-independence vanishing `St_ap` for unipotent coset sums).

**Main objects.**

- `GeneralLinearForms.ConverseTheoremPreliminaries.wl n`, `Pure f`, `Ker M \alpha`, `cv \alpha F`, `mu0 k m` (`Defs:24`, `:80`; `CuspFormCompleteness:14`, `:26`, `:28`): longest Weyl permutation matrix $w_l \in \mathrm{GL}_n(R)$ (`Fin.revPerm`), $K_\infty$-finite level-$M$ eigenform predicate `Pure`, symmetric compactly supported $O(m)$-conjugation-invariant level-$M$ smoothing kernels $\alpha : \mathrm{GL}_m(\mathbb{A}_k) \to \mathbb{R}_{\ge 0}$, right convolution $\mathrm{cv}(\alpha, F)$, and the finite quotient measure $\mu_0(k, m)$ on $\{g \in \mathrm{GL}_m(k) \backslash \mathrm{GL}_m(\mathbb{A}_k) : \log|\det g| \in [0, 1]\}$. *Same* classical Borel--Jacquet / Godement spectral setup for cusp forms with positive-real central invariance.
- `GeneralLinearForms.ConverseTheoremPreliminaries.InJ v \delta u x`, `chi v \delta \varpi u x`, `SimpleSupercuspidalTypeProps v \delta \varpi J \chi g` (`Defs:86`, `:89`; `SimpleSupercuspidalTypes:16`): affine Iwahori-filtration subgroup $J \subset \mathrm{GL}_m(k_v)$ scaled by powers of the additive-character conductor $\delta$, its linear character $\chi(x) = \psi_v\bigl(u^{-1}(\sum_{i=0}^{m-2} x_{i,i+1} + x_{m-1,0}\delta^m \varpi^{-1})\bigr)$, and the uniformizer-root normalizer $g$ ($g^m = \varpi I_m$, $|\det g|_v = q_v^{-1}$) whose non-triviality on every proper parabolic unipotent radical forces cuspidality. *Same* classical Gross--Reeder (2010) simple supercuspidalBushnell--Kutzko type.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.ConverseTheoremPreliminaries.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ConverseTheoremPreliminaries.CuspidalSpectralCompletenessStep` (`CuspFormCompleteness:75`): if a continuous integrable positive-scalar-invariant cuspidal function $D$ on $\mathrm{GL}_m(\mathbb{A}_k)$ is orthogonal on $\mu_0(k,m)$ to every `Pure` cusp form $\varphi$, then $\alpha * (\alpha * (\alpha * D)) = 0$ for every level-$M$ kernel $\alpha$.
- `GeneralLinearForms.ConverseTheoremPreliminaries.{SimpleSupercuspidalTypeExists, SimpleTypeAutomorphicCuspidal}` (`SimpleSupercuspidalTypes:80`, `:91`): for every $m \ge 2$ and finite place $v$ with additive-character conductor $\delta$ and uniformizer $\varpi$, a simple supercuspidal type $(J, \chi, g)$ exists, and any continuous $\mathrm{GL}_m(k)$-invariant function $D : \mathrm{GL}_m(\mathbb{A}_k) \to \mathbb{C}$ transforming by $(J, \chi)$ at $v$ satisfies `IsCuspidalFunction₂ D` (all proper parabolic constant terms vanish automatically).

**Uses and used by.** Imports `T545 RankinSelbergIntegrals` (2 edges), `T617 SmoothVectors` (1), `T574 RankinSelbergDefinitions` (1), `T608`, `T629`, `T510`, `T555 ReductionTheory`, `T613 MirabolicExpansion`, `T666`, `T634`. Imported by `T004 Proofs` (91 edges), `T505 GodementJacquet` (6), `T601` (1), `T112 UnramifiedPlaces` (1); `Fam` and `Spec` are also heavily referenced in `Challenge`.

**Results fed.** All 10 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T529 `AutomorphicForms.GeneralLinear.JacquetFunctionals` (15 files, 546 lines, 167 declarations)

**What it builds.** Formulates Jacquet's analytic construction, holomorphic continuation, and multiplicity-one uniqueness (`WhittakerUniqueness`) of archimedean Whittaker functionals $\lambda_{\mu, c}(L)$ on normalized smooth principal series $\mathrm{Ind}_B^{\mathrm{GL}_n(\mathbb{K})}(L)$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. Rather than relying solely on abstract Bruhat distribution theory, it builds explicit polynomial differential exponent-lowering operators (`PolynomialDifferentialOperatorSum`, `IsExponentLoweringOperator`) using last-row matrix coefficients $u_b(g) = \overline{g_{n,b}} / \sum_k |g_{n,k}|^2$ to shift exponents into the absolute-convergence chamber of the Jacquet integral, and proves uniqueness `Unq` by induction on the rank $n$ via open-Bruhat-cell sections `TT L \varphi \beta` (`St_u5`).

**Main objects.**

- `GeneralLinearForms.JacquetFunctionals.holomorphicFieldWord`, `ub k g`, `res F x`, `PolynomialDifferentialOperatorSum`, `FirstRowIntegral` (`JacquetFunctionals.Defs:15`, `:23`, `:28`--`:30`, `:33`): left-invariant holomorphic Lie-algebra differential operators on $\mathrm{GL}_{n+1}(\mathbb{K})$, normalized last-row rational weights $u_k(g)$, restriction $\mathrm{res}(F, x)(h) = F(\mathrm{up}(h) \sigma_{n+1} u_r(x)) |\det h|_{\mathbb{K}}^{-1/2}$ to the open mirabolic Bruhat cell, differential lowering sums $\sum_i p_i(\kappa) D_{w_i}(u_{k_i} f)$, and the inductive first-row Fourier integral $\int_{\mathbb{K}^n} \ell(\mathrm{res}(F, x)) e_{\mathbb{K}}(-c x_1)\, d\mu^n(x)$. *New* explicit differential-operator realization of Jacquet's analytic continuation of archimedean Whittaker integrals.
- `GeneralLinearForms.JacquetFunctionals.IsBorelEquivariantFunctional`, `Ell \mu p q \rho \chi f`, `TT L \varphi \beta` (`BorelEquivariantFunctionals:12`, `:23`; `WhittakerUniqueness:14`): $(B, L)$-equivariant continuous linear functionals on $\mathrm{Ind}_B(L')$, simple-root rank-one Tate-regularized intertwining functionals `Ell`, and the open-cell extension operator `TT : Ind_B^{GL_n} \times C_c^\infty(\mathbb{K}^n) \to Ind_B^{GL_{n+1}}`. *Same* classical Jacquet intertwining and Bruhat-section operators with explicit $C^N(U_n)$ seminorm bounds `PBk`.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.JacquetFunctionals.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.JacquetFunctionals.{JacquetFunctionalRankRecursion, St_u5}` (`WhittakerUniqueness:40`, `:44`): proves that the canonical Jacquet functional $\lambda_{\mu, c}$ satisfies the rank-$(n \to n+1)$ differential-lowering and first-row-integral recursion (`IsJacquetFunctionalExtension`), and proves by induction on $n$ (`Unq \mathbb{K} \mu n c \to Unq \mathbb{K} \mu (n+1) c`) that every continuous Whittaker functional on $\mathrm{Ind}_B^{\mathrm{GL}_n(\mathbb{K})}(L)$ ($c \neq 0$) is a scalar multiple $a \cdot \lambda_{\mu, c}(L)$ (Shalika/Wallach archimedean Whittaker uniqueness on principal series).
- `GeneralLinearForms.JacquetFunctionals.JacquetFunctionalProportional` (`BorelEquivariantFunctionals:34`): any continuous $B$-equivariant intertwining functional $\ell : \mathrm{Ind}_B(L') \to \mathbb{C}$ induces a right-translation intertwiner $\mathrm{Ind}_B(L') \to \mathrm{Ind}_B(L)$ scaling $\lambda_{\mu, c}$ and $\mathrm{Wf}_{\mu, c}$ by a single scalar $a \in \mathbb{C}$.

**Uses and used by.** Imports `T516 ArchimedeanRankinSelberg` (2 edges), `T539 ArchimedeanWhittakerIntegrals` (1), `T572 ArchimedeanWhittaker` (1). Imported by `T004 Proofs` (78 edges), `T516` (4), `T509` (1), `T563` (1), `T557` (1), `T618` (1).

**Results fed.** 10 of its 15 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T539 `AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals` (9 files, 413 lines, 115 declarations)

**What it builds.** Formulates the column-by-column unipotent folding and Fourier/Tate-inversion identities (`InductiveIdentity`, `UnipotentFolding`, `RankInduction`) that convert a rapid-decay Mellin-kernel Godement--Jacquet functional equation `FEk` on $\mathrm{GL}_n(\mathbb{K})$ into a triangular Rankin--Selberg integral identity (`St_P3`, `St_P4`) between `L4` (restriction of $W$ to lower-triangular matrices $\mathrm{up}(\mathrm{lw}(b)) \in \mathrm{GL}_r \hookrightarrow \mathrm{GL}_n$) and `R4` (Weyl-rotated block integral of $W(\sigma_n^r h_Y(\mathrm{lw}(b), Y) g)$ over $Y \in M_{r \times (n-r-1)}(\mathbb{K})$). It also packages the foundational archimedean Tate/Mellin inversion and Stirling $\Gamma^{-1}$ vertical-strip bounds (`MellinKernels`, `WeakEquations`, `TateFunctionalEquation`).

**Main objects.**

- `GeneralLinearForms.ArchimedeanWhittakerIntegrals.L3`, `R3`, `L4`, `R4` (`ArchimedeanWhittakerIntegrals.Statement:19`--`:26`): single-column ($j$-th step) and full $r$-column lower-triangular archimedean Whittaker integrands against rapid-decay multiplicative kernels $k_{L,i}, k_{R,i} : \mathbb{K}^\times \to \mathbb{C}$, including the sign shift $\varepsilon_{\mathbb{K}, n} = (-1)^{n-1} \in \mathbb{K}^\times$. *New* kernel-convolved formulation of Jacquet's archimedean $\mathrm{GL}_n \to \mathrm{GL}_r$ unipotent folding steps.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.ArchimedeanWhittakerIntegrals.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ArchimedeanWhittakerIntegrals.{EntireOfWeakEquation, WeakEquationOfEntire}` (`WeakEquations:15`, `:20`): equivalence between equality of multiplicative kernel convolutions $\int_X u(x) k_L(a \cdot l(x))\, d\alpha = \int_Y v(y) k_R(a \cdot l'(y))\, d\beta$ for all $a \in \mathbb{K}^\times$ and existence of an entire strip-bounded (or Gaussian-decaying) function $E(s)$ interpolating the Mellin transforms on $\mathrm{Re}(s) > \sigma_0$ and $\mathrm{Re}(s) < -\sigma_0$.
- `GeneralLinearForms.ArchimedeanWhittakerIntegrals.{St_P3, St_P4}` (`Statement:32`, `:35`): for any gauge-bounded Whittaker function $W$ on $\mathrm{GL}_n(\mathbb{K})$ ($r < n$) satisfying `FEk \mu id (k_L i) (k_R i) W` for rapid-decay kernels $(k_{L,i}, k_{R,i})_{i < r}$, both `L4` and `R4` are integrable and $\int L_4(b)\, d\mu^{\dim \mathrm{Tri}_r} = \int R_4(b, Y)\, d\mu^{\dim \mathrm{Tri}_r} d\mu_M(Y)$ holds pointwise in $(a, g) \in (\mathbb{K}^\times)^r \times \mathrm{GL}_n(\mathbb{K})$.

**Uses and used by.** Imports `T572 ArchimedeanWhittaker` (2 edges) and `T516 ArchimedeanRankinSelberg` (1). Imported by `T004 Proofs` (90 edges), `T516` (3), `T481` (2), `T509`, `T575`, `T529`.

**Results fed.** 7 of its 9 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T540 `AutomorphicForms.GeneralLinear.IwahoriForms` (18 files, 395 lines, 79 declarations)

**What it builds.** Formulates Iwahori-level and parahoric-character local representation theory at ramified finite places $v \in \mathrm{Pl}(k)$: Iwahori-fixed vectors `IsIwahoriFixed v F`, commuting $U_{v,i}$-type Iwahori--Hecke operators `IwahoriHeckeOperator₆` (`IwahoriOperatorsCommute₂`), character-averaging projections onto triangular-character eigenspaces `IwX v t \xi` of conductor $t$ (`ExistsCharacterAveragingFamily`), embedding of Iwahori-exponent cusp-form vectors into unramified local principal series (`UnramifiedPrincipalSeriesMap`, `Ell`), and conjugation/contragredient duality on labelled principal-series relations (`ConjugationDuality`).

**Main objects.**

- `GeneralLinearForms.IwahoriForms.IsIwahoriFixed v F`, `IwahoriHeckeOperator₆ v \varpi i F`, `NormalizedWhittakerSequence v c \varpi F y l` (`ExponentClassInvariance:11`; `IwahoriHeckeOperators:14`, `:17`): right invariance under the standard lower Iwahori subgroup $\{ \kappa \in \mathrm{GL}_n(\mathcal{O}_{k_v}) : |\kappa_{a,b}|_v < 1 \text{ for } b < a \}$, the $i$-th Iwahori--Hecke operator $\sum_{b \in M_{i \times (n-i)}(\mathcal{O}_k/\mathfrak{p}_v)} R_{u(\tilde{b})\,\mathrm{diag}(\varpi I_i, I_{n-i})} F$, and $\rho$-normalized Whittaker values along $\mathrm{GL}_m \hookrightarrow \mathrm{GL}_{m+1}$. *Same* classical Iwahori subgroup and commutative Bernstein subalgebra $U_{v,i}$-operators.
- `GeneralLinearForms.IwahoriForms.IsUnitaryCharactersOfLevel v t \xi`, `IwX v t \xi F`, `Ell v f \alpha \xi F` (`TriangularCharacterEigenvectors:13`, `:15`; `UnramifiedPrincipalSeriesMap:27`): $n$-tuples of unitary characters $\xi_a : \mathcal{O}_{k_v}^\times \to \mathbb{C}^\times$ of level $t$, deep-Iwahori character-equivariant vectors, and dual pairing embeddings realizing local $v$-translates of an Iwahori-fixed cusp form $\xi$ inside the unramified principal series $\mathrm{Ind}_B^{\mathrm{GL}_n(k_v)}(\mathrm{ch}_U(v,\alpha))$. *Same* classical Borel (1976) / Casselman Iwahori-fixed embedding into unramified principal series and Howe/Bushnell--Kutzko depth-$t$ regular toral types.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.IwahoriForms.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.IwahoriForms.{IwahoriOperatorPreservesFixed, IwahoriOperatorsCommute₂}` (`IwahoriHeckeOperators:21`, `:22`): `IwahoriHeckeOperator₆ v \varpi i` is independent of the choice of uniformizer $\varpi$, preserves `IsIwahoriFixed v`, and commutes pairwise for all $i, j \le n$.
- `GeneralLinearForms.IwahoriForms.{St_ell, St_emb, ExistsCharacterAveragingFamily}` (`UnramifiedPrincipalSeriesMap:35`, `:36`; `CharacterAveraging:10`): every cusp form $f$ with Iwahori exponents $\alpha \in (\mathbb{C}^\times)^{f.n}$ at $v$ admits an Iwahori-fixed class representative $\xi$ and an exact $G(k_v)$-translation isomorphism onto the subrepresentation generated by a nonzero Iwahori-fixed vector $F \in \mathrm{Ind}_B(\mathrm{ch}_U(v,\alpha))$; and finite character averaging projects any finite-level vector into `IwX v t \xi`.

**Uses and used by.** Imports `T487 GammaMultiplicativity` (1 edge), `T637 SatakeSystems` (1), `T550 RecurrencesAndSeparation` (1), `T626 LabelledPrincipalSeries` (1), `T586 WhittakerRays` (1), `T507 EigenvectorFromZeros` (1), `T510 Background` (1). Imported by `T004 Proofs` (80 edges), `T487` (2), `T515` (2), `T583` (2), `T618`, `T507`, `T558`, `T601`, `T573`, `T645`, `T597`, `T642`.

**Results fed.** 17 of its 18 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T542 `AutomorphicForms.GeneralLinear.AllFields` (5 files, 350 lines, 17 declarations)

**What it builds.** Proves `GeneralLinearForms.allFields`, descending functoriality, Rankin--Selberg products, everywhere-temperedness, Selberg-class membership, and Grand-RH transfer from totally real fields (`TotallyRealFunctorialityTheorem`) + weak transfers (`AllWeakTransfers`) to **arbitrary** number fields $K$ (neither totally real nor CM). The key arithmetic construction (`AllFields.real` in `DegreeOneField.lean`) takes any finite place $v \notin S$ of any number field $K$ and builds a totally real Galois extension $F'/\mathbb{Q}$ and composite $K'/K$ containing a prime $v' \mid v$ of relative inertia degree $1$ over *both* $K$ and $F'$ (via real cyclotomic subfields $\mathbb{Q}(\zeta_m + \zeta_m^{-1})$ with $m + 1 = N(v)$), allowing exact local Satake parameters at $v$ on $K$ to be read off from exact products over the totally real field $F'$.

**Main objects.**

- `GeneralLinearForms.AllFields.St_real` (`DegreeOneFieldStatement:8`): for every number field $K$, level integer $N$, level-place set $S$ (`OvN N S`), and place $v \notin S$, asserts the existence of a totally real Galois extension $F'/\mathbb{Q}$, a common extension $K'$ of $K$ and $F'$, a multiple $N'$ of $N$ and $6\,\mathrm{disc}(K')$, and a place $v' \in \mathrm{Pl}(K')$ lying over $v$ with $N' \notin \mathfrak{p}_{v'}$, $f(v'/K) = 1$, and $f(v'/F') = 1$. *New* arithmetic degree-one bridge eliminating CM/totally-real restrictions at any single target prime $v$.
- `GeneralLinearForms.Main.EveryPlaceOfFunctorialityAndTransfers` (`AllFields.Statement:8`): implication `TotallyRealFunctorialityTheorem -> AllWeakTransfers -> Laplace \land \forall k, Everywhere k \land SelbergClass \mathbb{Q} k \land (RH(\mathbb{Q}) \to RH(k) \land RH_{\mathrm{pairs}}(k)) \land \forall K/k, C1 k K \land BaseChangeExists k K`. *New* top-level bridge from totally-real functoriality to all number fields.

**Main theorems.**

- `GeneralLinearForms.AllFields.real` (`DegreeOneField:79`): proves `St_real` from `RecurrencesAndSeparation.{St_cs, St_sq, CyclotomicDegreeOnePlaceExists, St_pt}` using divisibility $m \mid (N(\mathfrak{p}) \mp 1)$ for primes where $\zeta_m + \zeta_m^{-1} \in \mathcal{O}_E \bmod \mathfrak{p}$ (`dvd_norm_sub_or_add`, `:27`).
- `GeneralLinearForms.AllFields.lifts_and_products` and `GeneralLinearForms.allFields` (`LiftsAndProducts:102`; `AllFields.Main:7`): proves unconditionally that `TotallyRealFunctorialityTheorem` and `AllWeakTransfers` imply `LiftsAndProducts` over every number field $K$, and hence `EveryPlaceOfFunctorialityAndTransfers`.

**Uses and used by.** Imports `T360 EveryPlace` (2 edges), `T550 RecurrencesAndSeparation` (1), `T519 InducedSystems` (1), `T557 ProductsFromTransfers` (1), and `Mathlib` CM-field / finite-field modules. Imported directly by `T020 NumberFields` (1 edge).

**Results fed.** All 5 modules lie in the import closure of 16+ `Results.*` theorems (15 theorems reached across 20 `Results`, including `ramanujan_selberg`, `functoriality_all_representations`, `galois_to_automorphic`, `automorphic_to_galois`, `riemann_hypothesis_automorphic_and_sato_tate`).

---

### T545 `AutomorphicForms.GeneralLinear.RankinSelbergIntegrals` (3 files, 326 lines, 77 declarations)

**What it builds.** Formulates the global Jacquet--Piatetski-Shapiro--Shalika (JPSS) Rankin--Selberg unfolding, test-vector preparation, ramified-place nonvanishing lower bounds, and partial $L$-function pole/continuation statements (`Good`, `Cont`, `Loc`) for pairs of cusp forms (both equal-rank $\mathrm{GL}_n \times \mathrm{GL}_n$ with a Schwartz Mirabolic/Eisenstein section $\Phi(\mathrm{lastRow}(g))$ and lower-rank $\mathrm{GL}_n \times \mathrm{GL}_m$, $m < n$, over an extension $k'/k$ via `Dat k k'` allowing quadratic Asai integrals as well as standard pairs!).

**Main objects.**

- `GeneralLinearForms.RankinSelbergIntegrals.Good S E s_0 \sigma_0 R B P`, `Loc S t \kappa H E`, `Cont H \kappa s_0 P K` (`RankinSelbergIntegrals.Integrals:15`, `:18`, `:28`): bounded meromorphic continuation of $\prod_{v \notin S} E_v(q_v^{-s})^{-1} = H(s)/(s - s_0)$ to $\{s : \mathrm{Re}(s) > 0,\, |s| < R\}$ with $\|H(s)\| \le B$ on $\mathrm{Re}(s) > 1/R$ and residue implication $(H(s_0) \neq 0 \implies P)$; unramified torus-eigenvalue expansion matching $\sum_{l \in \mathbb{Z}^m} c(l) q_v^{\langle 2\rho, l\rangle} (q_v^\kappa X)^{\sum l_j} = E_v(X)^{-1}$; and Mellin polar decomposition $\int_{\log|\det g| < 0} H(g) e^{(s-\kappa)\log|\det g|} d\mathrm{qm}_0 = J(s) + P/(s - s_0)$. *Variant* unifying standard $\mathrm{GL}_n \times \mathrm{GL}_m$ ($k' = k$) and quadratic Asai ($[k':k] = 2$) Rankin--Selberg integrals in one `Dat k k'` formalism with explicit polynomial level bounds $\|H(s)\| \le \exp(C\,\mathrm{lg}(S))$.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.RankinSelbergIntegrals.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.RankinSelbergIntegrals.{TestVectorFamilyEqualRank, TestVectorFamilyLowerRank, UnfoldingAlongTower}` (`Integrals:69`, `:77`, `:83`): constructs smooth compactly supported last-row cutoff test families $\Phi$ (for $m = n$) and projected $\mathrm{GL}_n$ cusp-form vectors $w$ (for $m < n$) with controlled gauge bounds `Fam` and unramified Shintani--Whittaker behavior `Whi`, and unfolds the $\mathrm{GL}_m$ Mellin integral step-by-step down the mirabolic unipotent tower $p = m, m-1, \dots, 0$.
- `GeneralLinearForms.RankinSelbergIntegrals.{RamifiedIntegralOfTestFamily, EulerProductFromLocalFactors}` (`TestVectorFamilies:95`, `:104`): proves a quantitative nonvanishing lower bound $c \exp(C \ln M') \le \bigl|\int_{\forall v \notin S,\, \mathrm{NK}_v(g)} a_0(t g) b(t g) e^{(s-\kappa)\log|\det g|} d\mathrm{qm}_0\bigr|$ on $\{|s| < R\}$ at bad places $S$, and factors the full integral divided by the $\mathrm{NK}^S$-integral into $\prod_{v \notin S} E_v(q_v^{-s})^{-1}$.

**Uses and used by.** Imports `T617 SmoothVectors` (1 edge), `T666 TwistsAndConjugates` (1), `T598 EulerProductPoles` (1). Imported by `T004 Proofs` (58 edges), `T528 ConverseTheoremPreliminaries` (2), `T683` (2), `T667`, `T691`, `T686`, `T551 ForcedZeros`, `T592 JacquetShalikaBound`, `T651 UniformDecay`.

**Results fed.** All 3 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T550 `AutomorphicForms.GeneralLinear.RecurrencesAndSeparation` (6 files, 241 lines, 81 declarations)

**What it builds.** Formulates two key separation mechanisms: (1) at a single finite place $v$ (`WhittakerRecurrences`, `LocalZetaIntegral`), linear recurrences $P(T)(a)_j = \sum_i c_i a_{j+i} = 0$ on normalized Whittaker ray sequences $\mathrm{sq}_v(c, \varpi, \varphi, y, j) = W_c(\varphi)(y \cdot \mathrm{diag}(\varpi^j, 1,\dots,1)) q_v^{j(n-1)/2}$ via $U_v$-shift operators (`St_U`) and the Casselman--Shalika/Shintani Pieri formula (`SphericalWhittakerShintaniFormula`), extracting Whittaker rays `Ray v f \alpha` at every nonzero root $\alpha$ of the minimal annihilating polynomial (`CommonRecurrenceRoots`); and (2) globally across field extensions $K/F$ (`LinearIndependence`, `Separation`), linear independence of shifted cuspidal trace functions on degree-$1$ places over $F$ and separation of Galois conjugates $g : K \hookrightarrow_F M$ inside $\mathrm{Ind}_K^F(c \otimes \kappa^j) \otimes D$ by escaping character powers $\kappa^j$ (`St_e1`--`St_e4b`).

**Main objects.**

- `GeneralLinearForms.RecurrencesAndSeparation.auxiliaryTransform P a`, `sq v c \varpi \Phi y j` (`WhittakerRecurrences:12`, `:15`): shift-polynomial action $(P(S) a)_j = \sum_i P_i a_{j+i}$ and normalized rank-$1$-coroot Whittaker sequence along $\mathrm{diag}(\varpi^j, I_{n-1})$. *Same* classical difference-operator recurrence on local Whittaker functions.
- `GeneralLinearForms.RecurrencesAndSeparation.DegreeOnePlacePairs F SM`, `HasTwistedInductionParameters F S c D \kappa Y` (`LinearIndependence:20`, `:28`): prime-power pairs $(u, r)$ of $M$ outside $S_M$ of inertia degree $1$ over $F$, and families $(Y_j)_{j \in \mathbb{N}}$ of shifted cuspidal multisets matching $\kappa(v)^{-j} \mathrm{ind}_{K/F}(c \otimes \kappa^j)(v|_F) \otimes D(v)$ at degree-$1$ places $v$ of $K/F$. *New* library-specific character-power separation tool isolating $c \otimes D$ from off-diagonal Galois-conjugate cross terms in Mackey decompositions of $\mathrm{Res}^F_K \mathrm{Ind}_K^F(c) \otimes D$!

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.RecurrencesAndSeparation.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.RecurrencesAndSeparation.{SphericalWhittakerShintaniFormula, CommonRecurrenceRoots, WhittakerDualBasisExpansion}` (`WhittakerRecurrences:30`, `:35`, `:37`): Shintani's explicit Pieri-symmetric-function formula for unramified Whittaker values $W_c(\varphi)(y \cdot \mathrm{diag}(\varpi^l)) = s_b(l) q_v^{-\langle \rho, l\rangle} W_c(\varphi)(y)$; existence of a nonzero recurrence polynomial $L \in \mathbb{C}[X]$ annihilating `sq v 1 \varpi \varphi y` for every diagonal-unit-fixed class vector $\varphi$ such that every root $\alpha \neq 0$ of $L$ gives `Ray v f \alpha`; and finite dual-basis expansion $\psi = \sum_{r=1}^N W_1(\psi)(g_r) e_r$ on finite-dimensional subspaces of a cuspidal class (Kirillov/Whittaker nondegeneracy).
- `GeneralLinearForms.RecurrencesAndSeparation.{TermsLinearlyIndependent, MultisetEqOfEscapingBounds, St_e4b}` (`LinearIndependence:48`, `:51`, `:52`): linear independence of shifted cuspidal trace systems restricted to $F$-degree-$1$ places of a Galois closure $M/F$, and cancellation of off-diagonal Mackey terms $O_j$ whose elements repeat for only finitely many powers $j \in \mathbb{N}$ of a free unramified Hecke character $\kappa$.

**Uses and used by.** Imports `T521 EisensteinSums` (2 edges), `T638 ComplexPlaces` (1), `T515 LocalZetaFunction` (1), `T557 ProductsFromTransfers` (1), `T607 ClassAdmissibility` (1). Imported by `T004 Proofs` (101 edges), `T668`, `T540`, `T542 AllFields`, `T325 Assembly`, `T521`, `T621`.

**Results fed.** 5 of its 6 modules lie in the import closure of 15+ `Results.*` theorems via `T360 EveryPlace`, `T542 AllFields`, and `T004 Proofs`.

---

### T551 `AutomorphicForms.GeneralLinear.ForcedZeros` (4 files, 237 lines, 48 declarations)

**What it builds.** Formulates the JPSS "forced zeros / no-bad-pole cancellation" theorem for partial Rankin--Selberg $L$-functions $L^S(s, A \times B)$ when one modifies the Euler factor at a single chosen place $v \notin S$ (`ModifiedEulerFactor`, `CompactMean`, `RankinSelbergGivenVectors`, `PartialLFunctionZeros`). By averaging a factored Rankin--Selberg integrand over a finite $K_v(M)$-permuted representative family $(\kappa_j)_{j \in J} \subset \mathrm{GL}_m(\mathcal{O}_{k_v})$ (`IsPermutedCompactFamily`), it replaces the unramified local factor at $v$ by a local mean torus series $E_v(X)$ associated to a Whittaker ray $\alpha$ of $f$ at $v$ and forces holomorphy / zero-pole constraints at $\mathrm{Re}(s) = 1$ (`St_rs1`, `St_rs3`).

**Main objects.**

- `GeneralLinearForms.ForcedZeros.ModifiedEulerFactor v z \gamma`, `IsPermutedCompactFamily v M \kappa`, `GivenVectorRankinSelbergData k m n` (`ChangedEulerFactors:12`; `CompactMean:14`; `RankinSelbergGivenVectors:10`): Euler-factor family replacing $\det(I - \gamma_v X)$ at $v$ by $1 - z X$, finite $K_v$-coset representative tuple $\kappa : J \to \mathrm{GL}_m(\mathcal{O}_{k_v})$ permuted up to the congruence subgroup $K_v(M_v)$ by left multiplication by $K_v$, and bundled Rankin--Selberg test-vector data at a chosen place $v \notin S$. *New* elementary finite-permutation replacement for Haar integration over $K_v$ when modifying a single local Rankin--Selberg Euler factor.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.ForcedZeros.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ForcedZeros.{ContinuationOfFactoredIntegral, St_rs1, St_rs3}` (`CompactMean:48`; `RankinSelbergGivenVectors:88`, `:91`): averaging a factored Rankin--Selberg integrand over a `IsPermutedCompactFamily` updates the local Euler factor at $v \notin S$ to $E_v$ while preserving `Good` meromorphic continuation on $\{0 < \mathrm{Re}(s),\, |s| < R\}$; for $m = n$ (`St_rs1`), nonvanishing of $H(1 + iu)$ forces a nonzero invariant period pairing $\mathrm{per}_u(w(\cdot y)\varphi') \neq 0$, while for $m < n$ (`St_rs3`), $H(1 + iu)$ must vanish (`Good ... (1 + u * I) ... False`, i.e.\ no pole at $1 + iu$, forcing zeros of $H$ whenever $E_v(q_v^{-(1+iu)})$ vanishes!).

**Uses and used by.** Imports `T586 WhittakerRays` (1 edge) and `T545 RankinSelbergIntegrals` (1). Imported by `T004 Proofs` (14 edges), `T509 ArchimedeanParameters` (1), `T570 WhittakerExponentBound` (1), `T607 ClassAdmissibility` (1).

**Results fed.** All 4 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T555 `AutomorphicForms.GeneralLinear.ReductionTheory` (3 files, 228 lines, 48 declarations)

**What it builds.** Formulates Borel--Harish-Chandra / Godement Siegel-set reduction theory on $\mathrm{GL}_n(k) \backslash \mathrm{GL}_n(\mathbb{A}_k)$ (`Part01`), unipotent subgroup normalizations (`MatrixSubgroups`), and inductive column-by-column Haar measures and fundamental domains on $N_l(\mathbb{A}_k) / N_l(k)$ (`HaarMeasure`). It establishes global Iwasawa decomposition (`St_iw`), Minkowski short-vector bounds on $\mathbb{A}_k^n$ (`St_mk`), adelic vector Poisson summation (`St_poi`), Siegel reduction `Red k n (cR k n)` (`St_red`), gauge-majorized integrability on mirabolic quotients $\mathrm{qm}(k, n, p)$ (`St_int`, `St_int0`), simple-pole residue evaluation of determinant-band periods `per u F` (`St_sl`), lower bounds on congruence-neighborhood Haar volumes (`St_vol`), and unramified Euler-product factorization of $\mathrm{qm}(k,n,0)$ integrals (`St_eu`).

**Main objects.**

- `GeneralLinearForms.ReductionTheory.UnipotentHaarMeasureProperties l \nu B`, `Rd k n C p t`, `Red k n C`, `Ga p N M K A`, `NK v g` (`HaarMeasure:16`; `Part01:87`--`:92`, `:120`): normalized Haar measure $\nu$ and bounded measurable fundamental domain $B$ for the $l$-th column-filtered unipotent subgroup `IsUnipotentTrivialColumns₂ l` with exact Levi/torus conjugation moduli; the Siegel root-ratio condition $t_j \cdot z_{\mathbb{R}}(-(\sum_{i \le j} \ln t_i)/(j+1)) \in \mathrm{box}(C)$ for $j < p$; the reduction constant $c_R(k,n)$; the gauge bound `Ga` on Siegel sets; and the local Iwasawa $N(k_v) K_v$-membership predicate `NK v g`. *Same* classical Godement / Borel Siegel-set reduction theory for $\mathrm{GL}_n(\mathbb{A}_k)$, built inductively by column steps without external algebraic-group libraries.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.ReductionTheory.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ReductionTheory.{ColumnMeasureInductionStep, St_red, St_int0, St_sl, St_eu}` (`HaarMeasure:50`; `Part01:94`, `:107`, `:109`, `:125`): inductive descent $l + 1 \to l$ constructing the probability fundamental domain and $e^{\langle 2\rho, \ln t\rangle}$ torus modulus on $N(\mathbb{A}_k)/N(k)$; global Siegel decomposition $\gamma g = y \cdot \mathrm{diag}(t) \cdot o$ with $\mathrm{Rd}_{k,n}(c_R, p, t)$ and $o \in \Omega(c_R)$; absolute convergence of gauge-bounded integrals $\int \|A(g)\| e^{\sigma \log|\det g|} d\mathrm{qm}_0 \le B K$ for $\sigma > n$; exact residue identity $\int_{\log|\det g| < 0} F(g) e^{s\log|\det g|} d\mathrm{qm}_n = \mathrm{per}_u(F)/(s - iu)$; and Euler-product factorization $\int H\, d\mathrm{qm}_0 / \int_{\mathrm{NK}^S} H\, d\mathrm{qm}_0 = \prod_{v \notin S} E_v^{-1}$.

**Uses and used by.** Imports `T579 AdelicAnalysis` (1 edge). Imported by `T004 Proofs` (35 edges), `T528 ConverseTheoremPreliminaries` (1), `T613 MirabolicExpansion` (1); `St_mat` alone is referenced 1,063 times across `T004` and downstream topics.

**Results fed.** All 3 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T557 `AutomorphicForms.GeneralLinear.ProductsFromTransfers` (9 files, 223 lines, 61 declarations)

**What it builds.** Formulates the algebraic-analytic bootstrap (`Defs`, `FiniteFibres`, `IsobaricSums`, `ProductsOverExtensions`, `RiemannHypothesisAscent`, `SolubleExtensions`, `UnramifiedHeckeCharacters`) deducing Rankin--Selberg products $c \boxtimes D$ over an extension $K/F$ from Rankin--Selberg products over the base $F$ plus weak induction and base change (`Tri F K`), and ascending the Riemann Hypothesis for cusp-form $L$-functions across number-field extensions. Using Frobenius reciprocity on Rankin--Selberg poles (`St_adj`), finiteness of base-change fibres (`St_fib`), and cyclotomic squares $F' = F(\zeta_m)$, $K' = K(\zeta_m)$ where $m + 1 = N(v)$ creates degree-$1$ places (`CyclotomicDegreeOnePlace`), it upgrades automorphy of $c \boxtimes D$ on $F$-degree-$1$ places (`I_sep`) to full automorphy outside bad places.

**Main objects.**

- `GeneralLinearForms.ProductsFromTransfers.Aut S \gamma`, `HasResidueDegreeOne F v`, `IsAutomorphicAtDegreeOnePlaces F S \gamma`, `ShiftedCuspidalTerm S`, `IsCyclotomicSquare T F K F' K'` (`ProductsFromTransfers.Defs:13`--`:16`, `:24`): formal isobaric automorphy of $\gamma : \mathrm{Sys}(k)$ off $S$, relative inertia degree $f(v/F) = 1$, agreement with an isobaric sum at all $v \notin S$ with $f(v/F) = 1$, single shifted cuspidal summands $(x, a) \in \mathbb{R} \times \mathrm{Sys}(k)$, and parallel $T$-cyclotomic extensions $(F'/F, K'/K)$ in a scalar-tower square. *New* library-specific degree-$1$-place automorphy predicate enabling descent of tensor products along non-normal / non-solvable field extensions once a Galois closure $M/F$ has weak transfers (`Tri F K`).
- `GeneralLinearForms.ProductsFromTransfers.archimedeanTypeCharacter n t` (`UnramifiedHeckeCharacters:13`): archimedean infinity-type character $x \in E_\infty^\times \mapsto \prod_w (x_w / |x_w|)^{n_w} \exp(i \sum_w t_w m_w \log |x_w|)$ whose triviality on global units $\mathcal{O}_k^\times$ characterizes extendability to an everywhere-unramified Hecke Grössencharakter (`UnramifiedCharacterOfInfinityType`). *Same* classical Hecke Grössencharakter infinity-type criterion.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.ProductsFromTransfers.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ProductsFromTransfers.{I_sep, CyclotomicDegreeOnePlace}` (`Defs:29`, `:36`): if $(F, K)$ satisfies `Tri F K` (exact products on $F$ plus weak transfers in a Galois closure $M/F$ containing $K$) and $\mathrm{res}_{K/F}(\mathrm{ind}_{K/F}(c \otimes e)) \otimes D$ is automorphic at $F$-degree-$1$ places for every unramified Hecke character $e$ of $K$, then $c \otimes D$ is automorphic at $F$-degree-$1$ places; and adjoining $(N(v) - 1)$-th roots of unity (`IsCyclotomicSquare {m}`) turns any place $v \notin S$ of $K$ into a place $v' \mid v$ of $K'$ with $f(v'/K) = 1$ and $f(v'/F') = 1$.
- `GeneralLinearForms.ProductsFromTransfers.{CuspidalLiftHasNoShift, St_sh, St_adj, St_fib}` (`FiniteFibres:12`, `:14`, `:22`, `:24`): base change of a cuspidal system $e$ has zero real shifts ($x_1 = 0$), automorphic induction of a cuspidal system $b$ has shifts $|x_1| < 1/2$, Frobenius-reciprocity pole comparison (`PoleComparisonOfProducts`) yields an isobaric constituent of $\mathrm{ind}_{K/k}(x)$ equal to $e$ off $T$ whenever $x$ occurs in $\mathrm{res}_{K/k}(e)$, and consequently only finitely many shifted cuspidal terms over $k$ contain a given $b$ in their base change to $K$.

**Uses and used by.** Imports `T510 Background` (2 edges), `T570 WhittakerExponentBound` (1), `T529 JacquetFunctionals` (1), `T509` (1), `T481` (1), `T516` (1), `T665 NormTwist` (1), `T597 SolubleTowers` (1), `T638 ComplexPlaces` (1), `T583 WeakTransferTowers` (1). Imported by `T004 Proofs` (56 edges), `T597` (3), `T521` (2), `T616 ExactTransfers`, `T550`, `T542 AllFields`, `T325 Assembly`, `T649`, `T645`.

**Results fed.** All 9 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace`, `T542 AllFields`, and `T004 Proofs`.

---
### T558 `AutomorphicForms.GeneralLinear.ClassicalMaassForms` (6 files, 216 lines, 68 declarations)

**What it builds.** Formulates the bridge between classical $\mathrm{SL}_n(\mathbb{Z})$ congruence Maass cusp forms $\varphi : \mathrm{GL}_n(\mathbb{R}) \to \mathbb{C}$ of level $N$ and infinitesimal character $l$ (`MaassFn N l \varphi`) and spherical adelic cusp forms $\Phi : \mathrm{GL}_n(\mathbb{A}_{\mathbb{Q}}) \to \mathbb{C}$ (`IsAdelicMaassFunction`, `Adelisation`), together with spectral extraction of joint unramified Hecke eigenforms inside closed right-translation-invariant subspaces `Good P` (`EigenformAdelic`, `EigenformInfinitePlace`).

**Main objects.**

- `GeneralLinearForms.ClassicalMaassForms.GaR R N \sigma`, `MemAdelicCongruenceGroup \tau R N g`, `IsAdelicExtensionByZero \tau R N \varphi \Phi`, `CuR N \varphi`, `IsAdelicMaassFunction` (`Adelisation:15`, `:17`, `:19`, `:21`--`:23`): congruence condition $N \mid (\sigma - I)_{a,b}$ for rows $a \in R$ in $\mathrm{SL}_n(\mathbb{Z})$ ($R = \{\mathrm{last}\}$ for $\Gamma_0(N)$, $R = \mathrm{univ}$ for $\Gamma(N)$), its open-compact adelic counterpart with $\det g_\infty > 0$, extension by left $\mathrm{GL}_n(\mathbb{Q})$-invariance and zero off the double coset, classical parabolic box constant-term vanishing over $[0, N]^{\dim N_{n,i}}$, and bounded continuous $\mathrm{SO}(n)$-invariant adelic Maass functions. *Same* classical Borel--Jacquet strong-approximation adelisation of $\Gamma(N) / \Gamma_0(N)$ Maass cusp forms on $\mathrm{GL}_n(\mathbb{R})$.
- `GeneralLinearForms.ClassicalMaassForms.tw u F`, `Good P` (`EigenformAdelic:15`, `:17`): imaginary determinant twist $F(g) e^{i u \log|\det g|}$ achieving positive-scalar central invariance, and closed $G(\mathbb{A}_k)$-translation and $C_c$-convolution stable subspaces of $C_b(\mathrm{GL}_n(\mathbb{A}_k))$. *Same* classical unitary central-character normalization and invariant subspace setup.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.ClassicalMaassForms.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ClassicalMaassForms.{ClassicalCuspidalImpliesAdelic, St_ad, SphericalCuspFormOfAdelicMaass, MaassFormGivesAdelicEigenform}` (`Adelisation:62`, `:65`, `:76`; `MaassParameter:13`): every classical level-$N$ Maass cusp form $\varphi$ (`MaassFn N l \varphi`) satisfies $\sum_{z \in l} z = 0$, lifts via `IsAdelicExtensionByZero` to a nonzero `IsAdelicMaassFunction` on $\mathrm{GL}_n(\mathbb{A}_{\mathbb{Q}})$, and yields a joint unramified spherical Hecke eigenform $f : \mathrm{Form}(\mathbb{Q})$ fixed by $\mathrm{SO}(n)$ with infinitesimal character $l$.
- `GeneralLinearForms.ClassicalMaassForms.{GoodSpaceContainsEigenform, EigenformOfArchimedeanKernels}` (`EigenformAdelic:34`; `EigenformInfinitePlace:19`): any nonzero cusp form $f$ inside a `Good` space $P$ (in particular, the subspace annihilated by rapidly integrable archimedean kernels $\mathcal{F}$) has non-zero inner product (after $e^{iu\log|\det|}$ twist) with an unramified joint Hecke eigenform $w_1 \in P$ extending its Satake parameters on any prescribed finite good set $T$.

**Uses and used by.** Imports `T505 GodementJacquet` (2 edges), `T481 ArchimedeanModels` (2), `T510 Background` (2), `T601 KernelsHeckeCharacters` (1), `T577 ClassicalHecke` (1), `T540 IwahoriForms` (1), `T563 SphericalVectors` (1). Imported by `T004 Proofs` (51 edges), `T577` (1), `T593 LaplaceEigenvalues` (1), `T573 TemperedEverywhere` (1).

**Results fed.** 3 of its 6 modules lie in the import closure of 16+ `Results.*` theorems (including `ramanujan_selberg` and `eigenvalue_one_quarter_implies_artin`) via `T360 EveryPlace` and `T004 Proofs`.

---

### T563 `AutomorphicForms.GeneralLinear.SphericalVectors` (8 files, 207 lines, 59 declarations)

**What it builds.** Formulates the non-archimedean Casselman--Shalika formula at $1$ (`UnramifiedPrincipalSeries`, `WhittakerValue`) and archimedean $\mathrm{SO}(n)$/$\mathrm{U}(n)$-spherical vector theory (`ArchimedeanLocal`, `ArchimedeanGlobal`), plus multi-place level-preserving vector alignment in a cuspidal class (`CommonVector`). At finite places, it characterizes the spherical Whittaker value $\Omega(\beta) = W_c(\mathrm{Sph}_v(\beta))(1)$ on $\mathrm{Tor}(n) = (\mathbb{C}^\times)^n$ as $K_0 \prod_{i < j} (1 - \beta_i / (q_v \beta_j))$ (`St_cs`) by combining positive-cone Laurent expansions (`HasConeMonomialExpansion`), simple-reflection intertwining functional equations (`TorusSwapFunctionalEquation`), a polynomial Liouville theorem on $T \leftrightarrow T^{-1}$, and Zariski density of $(S^1)^n \subset (\mathbb{C}^\times)^n$.

**Main objects.**

- `GeneralLinearForms.SphericalVectors.Sph v \beta`, `SphericalWhittakerValue v c \beta`, `PositiveRootProduct Q \beta` (`UnramifiedPrincipalSeries:14`, `:15`; `WhittakerValue:11`): unique $K_v$-spherical normalized vector ($F(1) = 1$) in the unramified principal series of parameter $\beta \in (\mathbb{C}^\times)^n$, its Whittaker functional at the identity, and the Casselman--Shalika product $\prod_{i < j} (1 - \beta_i / (Q \beta_j))$. *Same* classical Casselman--Shalika (1980) spherical Whittaker normalization factor.
- `GeneralLinearForms.SphericalVectors.bK o`, `FxK j \varphi`, `mK \nu j \varphi` (`ArchimedeanLocal:14`--`:16`): connected maximal-compact averaging weight $b_K(o) = 1 + \det o$ on $O(n)$ (for $\mathbb{K} = \mathbb{R}$, projecting onto $\mathrm{SO}(n)$) and $b_K(o) = 1$ on $U(n)$ (for $\mathbb{K} = \mathbb{C}$), $\mathrm{SO}(n)$/$\mathrm{U}(n)$ right-invariance `FxK`, and the compact projection operator $m_K$. *Variant* projecting onto $\mathrm{SO}(n) \subset O(n)$ by integrating against $1 + \det o$ over $O(n)$ without needing a separate Haar-measure construction on $\mathrm{SO}(n)$!

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.SphericalVectors.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.SphericalVectors.{CasselmanShalikaTorus, St_cs, St_heS}` (`WhittakerValue:26`; `UnramifiedPrincipalSeries:35`, `:36`): any Laurent polynomial $\Omega$ on $(\mathbb{C}^\times)^n$ having a negative-coroot-cone expansion $\Omega(\beta) = K_0 + \sum_{l \in s} a_l \beta^l$ ($\sum_{i \ge m} l_i \le 0$) and satisfying $(1 - \beta_a/(Q\beta_b)) \Omega(s_{a,b}\beta) = (1 - \beta_b/(Q\beta_a))\Omega(\beta)$ for $Q > 1$ equals $K_0 \prod_{i < j} (1 - \beta_i / (Q\beta_j))$; in particular $W_c(\mathrm{Sph}_v(\beta))(1) = K_0 \prod_{i < j} (1 - \beta_i / (q_v \beta_j))$ with $K_0 \neq 0$, and $\mathrm{Sph}_v(\beta)$ has spherical Hecke eigenvalues $q_v^{i(n-i)/2} e_i(\beta)$.
- `GeneralLinearForms.SphericalVectors.{SphericalVectorsAdjacentEntries, RealSphericalFormModel}` (`ArchimedeanLocal:29`; `ArchimedeanGlobal:26`): an $\mathrm{SO}(n)$-spherical real principal-series Whittaker model cannot have linked adjacent entries, and any real $\mathrm{SO}(n)$-fixed cusp form realized in $\mathrm{Ind}_B^{\mathrm{GL}_n(\mathbb{R})}(L_i)$ satisfies $\mathrm{Re}(x_2) > -1/2$ (hence $|\mathrm{Re}(x_2)| < 1/2$ by conjugate symmetry, i.e.\ Luo--Rudnick--Sarnak/Jacquet--Shalika archimedean bound $< 1/2$ for spherical forms!).

**Uses and used by.** Imports `T509` (2 edges), `T507` (2), `T510` (2), `T516` (2), `T578 LocalIntertwining` (2), `T638`, `T662`, `T529`, `T601`, `T597`, `T583`, `T618`, `T487`. Imported by `T004 Proofs` (51 edges), `T558` (1), `T020` (1), `T672` (1), `T597` (1).

**Results fed.** 7 of its 8 modules lie in the import closure of 15+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T570 `AutomorphicForms.GeneralLinear.WhittakerExponentBound` (6 files, 168 lines, 42 declarations)

**What it builds.** Formulates the ramified-from-unramified Whittaker exponent bootstrap `T1F k`: if a cusp form $f$ over $k$ has unramified Satake parameters bounded by $q_u^\delta$ (`Bdd f \delta`), then *every* Whittaker ray $\alpha$ of $f$ at *every* (even deeply ramified) finite place $v$ satisfies $\mathrm{ht}_v(\alpha) \le \delta$. Over totally real fields $k \neq \mathbb{Q}$ (`[k:\mathbb{Q}] > 1`), `DoublingInequality` proves the self-improving doubling inequality $2(\mathrm{ht}_v(\alpha) - \delta) \le E$ (`St_dbl`, iterating $E \mapsto E/2 \to 0$ from `St_half` $E = 1/2$!); over $\mathbb{Q}$ (`[k:\mathbb{Q}] = 1`), `RationalField` passes to a ramified quadratic real extension $\mathbb{Q}(\sqrt{p})$ at $v = (p)$ (`RamifiedQuadraticExtension`, `QuadraticLiftPoleOrders`) to reduce to $[K:\mathbb{Q}] = 2 > 1$, and `PrimeDegreeExtensions` propagates `T1F` up solvable and arbitrary weak-induction towers.

**Main objects.**

- `GeneralLinearForms.WhittakerExponentBound.IsWhittakerExponentBound k E`, `T1F k`, `ind K b`, `RamifiedQuadraticExtension k K v w p \delta` (`DoublingInequality:12`; `PrimeDegreeExtensions:10`; `InducedParameters:11`; `RationalField:19`): uniform excess bound $\mathrm{ht}_u(\alpha) \le \delta + E$ for Whittaker rays of $\delta$-bounded cusp forms, the sharp $E = 0$ bound `T1F k`, formal Satake induction $\mathrm{ind}_{K/k}(b)$, and a real quadratic extension $K = k(\sqrt{p})$ totally ramified at the rational prime $v = (p)$ ($w^2 = v$, $N(w) = N(v) = p$) and unramified at infinity. *New* ramified-exponent bootstrap transferring unramified Ramanujan bounds to arbitrary ramified places without full local Arthur/Bernstein--Zelevinsky classification.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.WhittakerExponentBound.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.WhittakerExponentBound.{St_dbl, QuadraticLiftPoleOrders, St_t10}` (`DoublingInequality:31`; `RationalField:37`, `:42`): when $[k:\mathbb{Q}] > 1$ is totally real and exact Rankin--Selberg products hold off level places, any uniform excess bound $\mathrm{ht}_u(\alpha) \le \delta + E$ ($E \ge 0$) implies $2(\mathrm{ht}_v(\alpha) - \delta) \le E$, hence $E = 0$; for $k = \mathbb{Q}$, comparing local rational-zeta orders across $K = \mathbb{Q}(\sqrt{p})$ (`\sum_i o'_i(z q_w^{x_i}) = o(z) + o_1(z)`) transfers $E = 0$ from $K$ down to $\mathbb{Q}$, proving `T1F k` for every totally real field $k$ under `LiftsAndProducts`.
- `GeneralLinearForms.WhittakerExponentBound.{InducedParametersPoleOrders, St_sol}` (`InducedParameters:21`; `PrimeDegreeExtensions:13`): matches local Godement--Jacquet rational-zeta pole orders across $p$-adic fibres under weak automorphic induction and propagates properties invariant under degree-$1$ and prime-degree Galois extensions to all solvable Galois extensions.

**Uses and used by.** Imports `T510 Background` (2 edges), `T551 ForcedZeros` (1), `T586 WhittakerRays` (1), `T487 GammaMultiplicativity` (1), `T661 HighlyRamifiedCharacters` (1). Imported by `T004 Proofs` (65 edges), `T494`, `T487`, `T509`, `T557`, `T578`, `T618`, `T583`, `T515` (`ind` is referenced 170 times).

**Results fed.** All 6 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T572 `AutomorphicForms.GeneralLinear.ArchimedeanWhittaker` (3 files, 165 lines, 72 declarations)

**What it builds.** Defines the base types, Haar/Fourier normalizations, rapid-decay multiplicative Mellin kernels, normalized smooth principal-series spaces, and Jacquet Whittaker functionals over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ (`[RCLike \mathbb{K}]`) used across all archimedean subpackages (`T481`, `T494`, `T509`, `T516`, `T529`, `T539`). It also states the existence, uniform gauge bounds, multiplicity-one uniqueness, and unlinked parameter-sorting theorems for archimedean Jacquet Whittaker functionals (`St_lam`, `St_wf`, `WhittakerFunctionalUniqueness₄`, `St_swap`, `St_sort`).

**Main objects.**

- `GeneralLinearForms.ArchimedeanWhittaker.CharacterEntry`, `iL`, `iR`, `rA`, `rB`, `md`, `ch`, `FEk`, `GG` (`ArchimedeanWhittaker.Basic:13`--`:21`, `:27`, `:30`, `:53`; `Defs:43`): character pair $(m, s) \in \mathbb{Z} \times \mathbb{C}$ representing $t \in \mathbb{K}^\times \mapsto (t/|t|)^m |t|_{\mathbb{K}}^s$ where $|t|_{\mathbb{K}} = \|t\|^{d_{\mathbb{K}}}$; inverse local Gamma factors $i_L(\mathbb{R}; m, s) = \Gamma_{\mathbb{R}}(s + (m \bmod 2))^{-1}$ and $i_L(\mathbb{C}; m, s) = \Gamma_{\mathbb{C}}(s + |m|/2)^{-1}$, dual factors $i_R(m, s) = i^{-w(m)} i_L(-m, 1-s)$, holomorphic/antiholomorphic infinitesimal-character coordinates $r_{A/B}(m,s) = s \pm \frac{d_{\mathbb{K}}-1}{2} m$, and the Mellin-kernel weak Godement--Jacquet relation `FEk` / `GG`. *Same* classical Knapp (1994) archimedean local Langlands parameters for $\mathrm{GL}_1(\mathbb{R})$ and $\mathrm{GL}_1(\mathbb{C})$.
- `GeneralLinearForms.ArchimedeanWhittaker.NormalisedPrincipalSeries L`, `IsLam \mu c l`, `lam \mu c`, `Wf \mu c L f`, `ze`, `zd` (`ArchimedeanWhittaker.Defs:33`, `:45`, `:52`--`:53`, `:65`--`:66`): smooth normalized principal series $\mathrm{Ind}_B^{\mathrm{GL}_n(\mathbb{K})}(L)$, axioms for the holomorphically varying Jacquet functional $\lambda_{\mu, c}(L)$ agreeing with $\int_{N(\mathbb{K})} f(w_l u) \overline{e_{\mathbb{K}}(c \sum u_{i,i+1})}\, du$ when integrable, the associated Whittaker function $W_f(g) = \lambda_{\mu,c}(L)(R_g f)$, and the unipotent-quotient Rankin--Selberg integrals `ze` and `zd`. *Same* classical Jacquet--Shalika archimedean Whittaker functional and local Rankin--Selberg integrals.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.ArchimedeanWhittaker.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ArchimedeanWhittaker.{St_lam, St_wf, WhittakerFunctionalUniqueness₄}` (`Statement:10`, `:12`, `:16`): existence of $\lambda_{\mu,c}$ satisfying `IsLam`, uniform rapid-decay gauge bounds `HasGaugeBound` on $W_f$ in compact exponent balls, and scalar uniqueness of continuous Whittaker functionals on `NormalisedPrincipalSeries L`.
- `GeneralLinearForms.ArchimedeanWhittaker.{St_swap, St_sort, UnlinkedRearrangementUnique}` (`Statement:27`, `:31`, `:33`): adjacent unlinked parameters ($\neg\mathrm{IsLinkedBelow}_{\mathbb{K}}(x, x')$, i.e.\ $i_L(x - x' + (0,1)) \neq 0$) have identical Whittaker spaces under transposition, and over $\mathbb{C}$ any parameter list $L$ admits a unique unlinked multiset rearrangement $\Phi$ preserving $(r_A, r_B)$ whose Whittaker space contains that of $L$.

**Uses and used by.** Imports `T505 GodementJacquet` (1 edge). Imported by `T539 ArchimedeanWhittakerIntegrals` (2 edges), `T481` (1), `T509` (1), `T516` (1), `T529` (1), `T004` (1) (`CharacterEntry` is referenced 1,229 times and `md` 931 times).

**Results fed.** All 3 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T573 `AutomorphicForms.GeneralLinear.TemperedEverywhere` (2 files, 164 lines, 65 declarations)

**What it builds.** Formulates the harmonic-analytic upgrade from almost-everywhere unramified Satake unitarity (`f.IsTemperedAtAlmostAllPlaces`) to full local temperedness `f.Tempered` at **every** finite and archimedean place (`TemperedEverywhere.Statement`), using Harish-Chandra's spherical function $\Xi$ on $\mathrm{GL}_{m+1}(K)$ (`HarishChandraFunctionProperties`), Kunze--Stein / $L^{2+\varepsilon}(\mathrm{SL}_{m+1})$ matrix-coefficient integrability (`XiB`), Capelli operator weighted-$L^2$ norm lowering (`Low`), and 3-place adapted test functions (`IsAdapted₂`) combining a simple supercuspidal type at $u_0$, a distinct-on-units deep Iwahori character at $u_1$, and $N_{u_2} K_{u_2}$-support at $u_2$.

**Main objects.**

- `GeneralLinearForms.AdaptedFunctions.HarishChandraFunctionProperties d \Xi`, `XiB \Xi c`, `Low`, `SmoothingImprovesBound` (`TemperedEverywhere.Defs:35`, `:42`, `:67`, `:70`): axioms for the local Harish-Chandra $\Xi$-function dominating $\sigma$-torus-bounded functions by $\Xi(g)\,\mathrm{sz}(g)^{2 m d \sigma}$ with $\Xi \cdot \mathrm{sz}^\varepsilon \in L^p(\ker\det)$ for every $p > 2$, and archimedean Capelli differential inequalities (`nw lam \omega f \le C \cdot nw lam \omega (caps u f)`) showing that iterated smooth convolution improves Whittaker torus-decay exponents $\sigma_0 < 1/2$ arbitrarily close to $0$ when the infinitesimal character has half-integer real parts! *Same* classical Harish-Chandra $\Xi$-majorization coupled with a *new* Capelli-smoothing Whittaker bootstrap.
- `GeneralLinearForms.AdaptedFunctions.AuxiliaryPlaceData k`, `IsAdapted₂ D A`, `HasIwahoriTypePlaces k m` (`Defs:104`, `:113`, `:123`): triple of distinct auxiliary finite places $(u_0, u_1, u_2)$ carrying a simple supercuspidal type, a distinct-on-units deep Iwahori character, and an Iwasawa cutoff, used to embed arbitrary local behavior into globally cuspidal almost-everywhere-tempered forms. *New* 3-place Poincaré/trace isolation gadget.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.TemperedEverywhere.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.TemperedEverywhere.{TemperedAtInfinitePlaces, St_core, St_ev}` (`TemperedEverywhere.Statement:22`, `:24`, `:25`): given weak Rankin--Selberg products `WPr k`, the ramified Whittaker exponent bound `T1F k` (giving `Rb k 0`), and half-integral real parts of archimedean infinitesimal characters `HalfIntegralAtInfinity k`, every cusp form $f$ over $k$ that is tempered at almost all places (together with its cuspidal class) satisfies `f.Tempered` (everywhere unramified $|z| = 1$, $U_{v,i}$ bounds at every finite place, $L^{2+\varepsilon}(\ker\det)$ matrix coefficients at every finite and infinite place, and purely imaginary archimedean parameters!).

**Uses and used by.** Imports `T510`, `T540`, `T575`, `T558`, `T505`, `T481`, `T622 PoincareParseval`, `T647 ArchimedeanBounds`, `T689 HarishChandraFunction`, `T656 GlobalArchimedeanVectors`, `T653 FiniteTemperedness`. Imported by `T004 Proofs` (9 edges), `T647`, `T653`, `T656`, `T689`, `T622`, `T325 Assembly`, `T619`, `T616`, `T631`.

**Results fed.** Both modules lie in the import closure of 16+ `Results.*` theorems (directly powering `Results.ramanujan_selberg` and `Results.genericTempered`) via `T360 EveryPlace` and `T004 Proofs`.

---

### T574 `AutomorphicForms.GeneralLinear.RankinSelbergDefinitions` (1 file, 163 lines, 75 declarations)

**What it builds.** Defines the core global adelic types, group homomorphisms, Borel measurability instances, Tate additive character $\psi : \mathbb{A}_k \to \mathbb{C}^\times$, iterated mirabolic/Whittaker Fourier coefficients `co c p \varphi`, quotient measures `qm k n p`, and field-extension adelic embeddings `Ext k k'` / `Dat k k'` used throughout the entire `AutomorphicForms` folder. Unlike pure statement modules, it proves in-place that upper-left block matrix padding `up : GL_m(R) ->* GL_n(R)` is a group homomorphism (`inc_mul`) and that unit groups $M^\times$ of second-countable monoids inherit second-countable topology (`sc_units`, giving Borel measurability of $\mathbb{A}_k^\times$ and $\mathrm{GL}_n(\mathbb{A}_k)$).

**Main objects.**

- `GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k`, `EE k`, `AdelicBoundedContinuous k n`, `pinf`, `pv`, `ev`, `lnd`, `psi`, `IsDif` (`RankinSelbergDefinitions.Defs:47`, `:45`, `:66`, `:69`, `:75`, `:81`, `:85`, `:94`, `:95`): local compactness / second countability / Hausdorff typeclass on $\mathbb{A}_k$ (referenced 2,295 times), archimedean mixed space $E_\infty = k \otimes_{\mathbb{Q}} \mathbb{R}$, bounded continuous functions $\mathrm{GL}_n(\mathbb{A}_k) \to_b \mathbb{C}$, place projections and inclusions, idele log-norm $\log|\det g|_{\mathbb{A}_k}$, canonical additive character $\psi(x) = \exp(2\pi i\,\mathrm{Tr}_{E_\infty/\mathbb{R}}((x - \xi)_\infty))$ for $x - \xi \in \widehat{\mathcal{O}}_k$, and the inverse-different idele predicate `IsDif D`. *Same* classical Tate (1950) adelic harmonic-analysis primitives.
- `GeneralLinearForms.RankinSelbergDefinitions.up`, `co c p \varphi`, `IsCuspidalFunction₂ \varphi`, `qm k n p`, `per u F`, `Ext k k'` (`Defs:26`, `:134`, `:135`, `:128`, `:138`, `:143`): upper-left block embedding $g \mapsto \mathrm{diag}(g, I_{n-m})$, $(n - 1 - p)$-fold iterated column-average Fourier coefficient (`co c 0 \varphi` = full generic $c$-Whittaker coefficient on $\mathrm{GL}_n(\mathbb{A}_k)$!), integral-form cuspidality across all proper maximal parabolics, Haar quotient measure restricted to a fundamental domain for row-$p$ rational unipotent matrices, band $[0,1]$ determinant period `per u F`, and continuous ring embeddings $\iota : \mathbb{A}_k \hookrightarrow \mathbb{A}_{k'}$ compatible with all infinite and finite completions. *Same* classical Shalika/JPSS mirabolic-to-Whittaker unfolding tower.

**Main theorems.**

- `GeneralLinearForms.RankinSelbergDefinitions.inc_mul` (`Defs:18`): for $m \le n$, the rectangular coordinate-inclusion matrix $I_{n,m} \in M_{n \times m}(R)$ satisfies $I_{n,m}^\top I_{n,m} = I_m$, discharging `map_mul'` for `up : GL (Fin m) R ->* GL (Fin n) R`.
- `GeneralLinearForms.RankinSelbergDefinitions.sc_units` (`Defs:58`): for any second-countable topological monoid $M$, $M^\times$ is second-countable via `Units.isEmbedding_embedProduct`, providing `SecondCountableTopology` on $(\mathbb{A}_k)^\times$ and $\mathrm{GL}_n(\mathbb{A}_k)$.

**Uses and used by.** Imports `T623 SymmetricFunctions` (1 edge). Imported directly by `T020 NumberFields` (2 edges), `T579 AdelicAnalysis` (1), `T528 ConverseTheoremPreliminaries` (1), and transitively re-exported to virtually every module in `AutomorphicForms` (`AdeleTopologyProperties` has 2,295 references, `pv` 1,773, `gv` 1,717, `EE` 1,453, `AdelicBoundedContinuous` 1,279, `up` 1,265, `lnd` 1,005, `co` 847).

**Results fed.** Its single module lies in the import closure of 16+ `Results.*` theorems and its two theorems reach **all 24 of 24** traceable `Results.*` theorems (`REACH2 = 24/24`, including `p_curvature_theorem` via transitive imports!).

---

### T575 `AutomorphicForms.GeneralLinear.CayleyRelation` (6 files, 151 lines, 39 declarations)

**What it builds.** Formulates the archimedean Cayley determinant-differential shift relation (`CayleyShiftRelation H H' m`) connecting global Dirichlet-twisted Godement--Jacquet Euler products $H(s) = L^T(s, a \otimes \chi)$ and $H'(s) = L^T(s, a^\vee \otimes \chi^{-1})$ to the summed archimedean infinitesimal-character multiset $m = \sum_{\sigma : k \hookrightarrow \mathbb{C}} l_\sigma$ over an arbitrary number field $k$. Applying $\prod_{\sigma : k \hookrightarrow \mathbb{C}} D_\sigma^2$ (`ProductSquaredCayleyOperator`) to a compactly supported archimedean matrix bump function $b$ multiplies $A_0(M, b, \varphi, s - 2 + (n-1)/2)$ by the Bernstein-Sato-type polynomial $\prod_{z \in m} (s - 1 + z)(s - 2 + z)$ (`St_rec`) while shifting the Fourier dual $B_0$ by $w \mapsto w + 2$ (`FourierCayleyDualSide`), proving that an unramified Euler product uniquely determines $\sum_\sigma l_\sigma$ (`St_key`).

**Main objects.**

- `GeneralLinearForms.CayleyRelation.CayleyShiftRelation H H' m`, `ProductSquaredCayleyOperator b`, `A1 M b \Phi w t` (`CayleyRelation.Defs:10`, `:16`, `:20`): existence of nonzero entire functions $U, V$ and $C \neq 0$ such that $U(s) H(s - 2) = \bigl(\prod_{z \in m} (s - 1 + z)(s - 2 + z)\bigr) H(s) V(s)$ and $U(1 - s) H'(s + 2) = C H'(s) V(1 - s)$ for $\mathrm{Re}(s) > \sigma_0$; the composition of $D_\sigma^2$ over all complex embeddings $\sigma : k \hookrightarrow \mathbb{C}$; and the partial-determinant-weighted congruence matrix zeta integral `A1`. *New* elementary $s \mapsto s \pm 2$ differential-shift method extracting archimedean infinitesimal-character sums directly from global Godement--Jacquet integrals without full archimedean $\Gamma$-factor evaluation over mixed-signature fields!

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.CayleyRelation.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.CayleyRelation.{St_step, St_rec, St_rel}` (`ZetaIntegralRecursion:37`, `:41`; `FourierTransformRelation:20`): each application of $D_\sigma$ to $b$ shifts the $\sigma$-exponent $t_\sigma \mapsto t_\sigma + 1$ in `A1` with factor $(-1)^n \prod_{z \in l_\sigma} (z + w - t_\sigma - (n+1)/2)$; applying $\prod_\sigma D_\sigma^2$ yields $\prod_{z \in \sum_\sigma l_\sigma} (s - 1 + z)(s - 2 + z) A_0(s - 2 + (n-1)/2)$ and hence `EulerProductCayleyRelation` for all sufficiently deep Dirichlet twists $\chi \pmod{M_0^{2j}}$.
- `GeneralLinearForms.CayleyRelation.{ReflectedShiftsDetermineMultiset, St_key}` (`RelationUniqueness:12`, `:15`): a multiset $m \subset \mathbb{C}$ is uniquely determined by $m.\mathrm{map}(1 - \cdot) + m.\mathrm{map}(2 - \cdot)$, so if two finite products $\prod_i H_i(s) = \prod_j J_j(s)$ and $\prod_i H'_i(s) = \prod_j J'_j(s)$ agree and are nonvanishing for $\mathrm{Re}(s) > \sigma_1$ where $(H_i, H'_i)$ satisfies `CayleyShiftRelation` for $m_i$ and $(J_j, J'_j)$ for $m'_j$, then $\sum_i m_i = \sum_j m'_j$ (`ExponentsAdd` across isobaric products and transfers!).

**Uses and used by.** Imports `T599 DeterminantOperators` (2 edges), `T510 Background` (1), `T597 SolubleTowers` (1), `T539 ArchimedeanWhittakerIntegrals` (1). Imported by `T004 Proofs` (29 edges), `T325 Assembly` (1), `T597` (1), `T573 TemperedEverywhere` (1).

**Results fed.** All 6 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace`, `T325 Assembly`, and `T004 Proofs`.

---

### T577 `AutomorphicForms.GeneralLinear.ClassicalHecke` (4 files, 138 lines, 45 declarations)

**What it builds.** Formulates the classical arithmetic of $\Gamma_0(N)$ Hecke operators $T_m^\chi$ (`Tm \chi m`) on $\mathrm{GL}_{n+1}(\mathbb{R})$ via integer Hermite normal form matrices `HermiteNormalForms (n+1) m` (`HermiteNormalForms`, `HermiteCosets`) and connects them to unramified Satake parameters of adelic cusp forms on $\mathrm{GL}_{n+1}(\mathbb{A}_{\mathbb{Q}})$ (`AdelicLevelFunctions`, `MaassToAdelicForms`). It matches the prime-power Hecke generating series $\sum_{k \ge 0} \mu_T(\chi, b, p^k) X^k$ with the inverse Euler factor $\prod_{z \in a_v} (1 - \chi(p)\bar{z} X)^{-1}$ via complete homogeneous symmetric functions `hZ` and deduces classical divisor-function bounds $\|c_m\| \le d_{n+1}(m) m^\delta$.

**Main objects.**

- `GeneralLinearForms.ClassicalHecke.IsIntegralWithLastRowModN v N x c`, `HasNebentypusLevel \chi \Psi`, `muT \chi b m` (`AdelicLevelFunctions:13`, `:16`, `:17`): local $K_0(N)_v$ condition $x \in \mathrm{GL}_{n+1}(\mathbb{Z}_p)$ with last row congruent to $(0,\dots,0, c) \bmod N$, adelic Nebentypus transformation $\chi(c)\Psi(g \kappa) = \Psi(g)$, and multiplicative classical Hecke eigenvalue $\mu_T(\chi, b, m) = \chi(m) \prod_{p^k \parallel m} h_k(b_p)$. *Same* classical $\Gamma_0(N)$ Nebentypus level subgroup and Shimura/Tamagawa $\mathrm{GL}_n$ Hecke operators.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.ClassicalHecke.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ClassicalHecke.{St_bij, St_sum, HeckePrimePowerSatakeAction}` (`HermiteCosets:21`, `:23`; `AdelicLevelFunctions:36`): for any prime $p$ with $q_v = p$, $C \mapsto C^\top K_v$ is a bijection between `HermiteNormalForms n (p^k)` and $\{x K_v \in \mathrm{GL}_n(\mathbb{Q}_p)/K_v : x \in M_n(\mathbb{Z}_p),\, v_p(\det x) = k\}$, evaluating $\sum_{C \in \mathrm{HNF}_n(p^k)} \Psi(g \cdot j_v(C^{-1})) = p^{k(n-1)/2} h_k(a^{-1}) \Psi(g)$ and $T_{p^k}^\chi(\Psi|_{\mathrm{GL}_{n+1}(\mathbb{R})}) = \chi(p)^k h_k(a_v^{-1}) \Psi|_{\mathrm{GL}_{n+1}(\mathbb{R})}$ for $p \nmid N$.
- `GeneralLinearForms.ClassicalHecke.MaassFormHasAdelicCuspForm` (`MaassToAdelicForms:27`, alias for `ClassicalForms.LastCl1`): every classical $\Gamma_0(N)$ Maass cusp form $\varphi$ on $\mathrm{GL}_{n+1}(\mathbb{R})$ of Nebentypus $\chi$ and infinitesimal character $l$ corresponds to an adelic cusp form $f : \mathrm{Form}(\mathbb{Q})$ unramified outside $p \mid N$ whose Satake parameters control every Hecke eigenvalue $c_m$ by $\|c_m\| \le d_{n+1}(m) m^\delta$ and inverse Euler series at all primes $p \nmid N$ (feeding `Results.ramanujan_selberg`).

**Uses and used by.** Imports `T558 ClassicalMaassForms` (1 edge), `T510 Background` (1), `T618 SphericalZetaIntegral` (1). Imported by `T004 Proofs` (34 edges), `T558` (1), `T020 NumberFields` (1).

**Results fed.** All 4 modules lie in the import closure of 16+ `Results.*` theorems (directly feeding the classical $\Gamma_0(N)$ Hecke-eigenvalue half of `Results.ramanujan_selberg`) via `T360 EveryPlace` and `T004 Proofs`.

---

### T578 `AutomorphicForms.GeneralLinear.LocalIntertwining` (5 files, 138 lines, 29 declarations)

**What it builds.** Formulates non-archimedean simple-reflection intertwining operators $M_i(a/b)$ on finite-level vectors in unramified principal series $\mathrm{Ind}_B^{\mathrm{GL}_n(k_v)}(L)$ (`Defs`, `IntertwiningOperator`), computes their exact scalar action on local Whittaker functionals (`IntertwinerWhittakerCoefficient`), embeds finite-level vectors into Laurent-polynomial families over $\mathrm{Tor}(n)$ (`ExistsFlatFamily`, `FamilyWhittakerIsLaurentPolynomial`), and extracts rational local $\mathrm{GL}_{m+1} \times \mathrm{GL}_m$ pair series $P_\Gamma / Q_\Gamma$ matching global isobaric Godement--Jacquet pole orders (`PairLocalSeriesRelation`).

**Main objects.**

- `GeneralLinearForms.LocalIntertwining.IsNormalisedIntertwiningValue`, `NormalisedIntertwiningOperator v \mu i \chi F g` (`LocalIntertwining.Defs:29`, `:31`): defines the regularized simple-root intertwining integral without analytic continuation by its exact stabilized ball formula for $j \ge j_0$:
  $$(1 - \chi) \int_{|y|_v \le q_v^j} F(s_i u_i(y) g)\, d\mu(y) + \chi^{j+1}(1 - q_v^{-1}) F(g), \qquad \chi = \beta_i / \beta_{i+1},$$
  which is independent of $j \ge j_0$ for locally constant $F$ even at $\chi = 1$! *New* purely algebraic finite-ball stabilization formula for non-archimedean $(1 - \chi)$-normalized rank-one intertwining operators.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.LocalIntertwining.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.LocalIntertwining.{St_N, IntertwinerMapsPrincipalSeries, IntertwinerWhittakerCoefficient}` (`IntertwiningOperator:10`, `:12`, `:28`): the regularized value stabilizes for $j \ge j_0$, defines a $G(k_v)$-intertwining map $\mathrm{Ind}_B(A \mathbin{+\!\!+} [a, b] \mathbin{+\!\!+} C) \to \mathrm{Ind}_B(A \mathbin{+\!\!+} [b, a] \mathbin{+\!\!+} C)$ preserving congruence level $t$, and scales `PrincipalSeriesWhittakerFunction v c` by $(a/b)^d (1 - b / (q_v a))$ where $d \in \mathbb{Z}$ is the conductor exponent of $\psi_v(c \cdot -)$.
- `GeneralLinearForms.LocalIntertwining.PairLocalSeriesRelation` (`LocalPairSeries:14`): equates the nonzero root-multiplicity difference $\mathrm{ord}_{z^{-1}}(P_\Gamma) - \mathrm{ord}_{z^{-1}}(Q_\Gamma)$ of the local $\mathrm{GL}_{m+1} \times \mathrm{GL}_m$ torus power series at $v \in S$ with the sum $\sum_i o'_i(z q_v^{Y.x_i})$ of local Godement--Jacquet orders across an isobaric weak product $Y$.

**Uses and used by.** Imports `T487 GammaMultiplicativity` (2 edges), `T494` (1), `T509` (1), `T570` (1), `T662` (1), `T510` (1), `T515` (1). Imported by `T004 Proofs` (21 edges) and `T563 SphericalVectors` (2).

**Results fed.** All 5 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T579 `AutomorphicForms.GeneralLinear.AdelicAnalysis` (2 files, 135 lines, 37 declarations)

**What it builds.** Formulates the complete suite of foundational topological, measure-theoretic, and Pontryagin-duality statements on $\mathbb{A}_k$, $\mathbb{A}_k^\times$, and $\mathrm{GL}_n(\mathbb{A}_k)$ (`Statement`, `Convergence`) proved in `T004` from Mathlib's `AdeleRing`: local compactness and restricted-product topology (`AdeleComponentProperties`, `AdelicGLComponentProperties`), strong approximation and the fundamental domain $D_0(k)$ for $\mathbb{A}_k / k$ (`St_sa`), product-formula vanishing of $\ln : \mathbb{A}_k^\times \to \mathbb{R}$ on $k^\times$ and compactness of norm-1 idele boxes (`IdeleLogNormProperties`, `St_cpt`), self-duality and character separation of $\psi : \mathbb{A}_k / k \to S^1$ (`St_psi`, `St_sep`, `St_four`), equivalence between `RamanujanSelberg.IsCuspForm` and `IsCuspidalFunction₂` (`St_cusp`), and central-character extraction for cusp forms (`St_char`).

**Main objects.**

- `GeneralLinearForms.AdelicAnalysis.AdeleComponentProperties k`, `AdelicGLComponentProperties k n`, `IdeleLogNormProperties k`, `AdelicAverageProperties k \iota` (`AdelicAnalysis.Statement:11`, `:28`, `:47`, `:71`): structured record interfaces bundling continuity, extensionality, restricted-product realization, congruence neighborhood bases, Artin product formula $\ln(\iota(x)) = 0$ for $x \in k^\times$, and Fubini/translation/$\mathrm{GL}_\iota(k)$-invariance of Haar averages `avg` on $(\mathbb{A}_k / k)^\iota$. *Same* classical Tate (1950) / Weil *Basic Number Theory* foundations packaged as clean `Prop` records so downstream modules never unfold `RestrictedProduct` internals.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.AdelicAnalysis.*` and wired in `T470 BridgeRamanujan`, `T523 BridgeTransfers`, and `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.AdelicAnalysis.{AdelesLocallyCompact, St_bas, St_box, St_sa, St_psi, St_dif, St_four}` (`Statement:10`, `:26`, `:27`, `:42`, `:58`, `:60`, `:87`): local compactness of $\mathbb{A}_k$, compactness of $\mathrm{box}(R)$, existence of a measurable fundamental domain $D_0(k)$ for $k \subset \mathbb{A}_k$ with dense $k + E_\infty \subset \mathbb{A}_k$, existence of a different idele $D \in \mathbb{A}_k^\times$ (`IsDif D`), and pointwise Fourier expansion $F(x) = \sum_{\xi \in k^\iota} \widehat{F}(\xi)\psi(\xi \cdot x)$ for $k^\iota$-periodic functions with $\ell^1$ Fourier coefficients.
- `GeneralLinearForms.AdelicAnalysis.{St_cusp, St_char, QuadraticExtensionDatumExists}` (`Statement:89`, `:102`, `:108`): equivalence of `IsCuspForm` and bounded continuous central-eigencharacter `IsCuspidalFunction₂`, unitarity of the central Hecke character $\eta$ of every cusp form ($\|\prod_{z \in a_v} z\| = 1$), and quadratic-extension trace/Haar splitting $(\mathbb{A}_{k'}/k')^\iota \simeq (\mathbb{A}_k/k)^\iota \oplus \theta(\mathbb{A}_k/k)^\iota$.

**Uses and used by.** Imports `T574 RankinSelbergDefinitions` (1 edge). Imported by `T004 Proofs` (28 edges), `T470 BridgeRamanujan` (1), `T555 ReductionTheory` (1) (`AdeleComponentProperties` has 1,150 references and `St_cmp` 1,105 references).

**Results fed.** Both modules lie in the import closure of 16+ `Results.*` theorems via `T470`, `T523`, `T360`, and `T004`.

---

### T583 `AutomorphicForms.GeneralLinear.WeakTransferTowers` (6 files, 118 lines, 16 declarations)

**What it builds.** Formulates weak base change `WLf f D` and weak automorphic induction `IsWeakInduction e Y` as relations between cusp forms and real-shifted isobaric sums (`Defs`), proves their composition along field towers $F \subseteq E \subseteq K$ (`Towers`) and preservation of degree/rank $\sum_j (D.f_j).n = f.n$ (`EulerProducts`), matches twisted local Godement--Jacquet rational-zeta pole orders across $p$-adic fibres (`EqualIsobaricSums`, `UnramifiedCharacters`), and states the prime-degree Galois step `St_hLI` (`PrimeDegreeStep`) deriving both `HasL F E` and `HasWeakInductions F E` when $[E:F]$ is prime.

**Main objects.**

- `GeneralLinearForms.WeakTransferTowers.WLf f D`, `IsWeakInduction e Y`, `HasL F E`, `HasWeakInductions F E` (`WeakTransferTowers.Defs:13`--`:20`): cofinite Satake matching of $D$ on $E$ with $\{z^{f(w/v)} : z \in a_v\}$ (weak base change) and of $Y$ on $F$ with $\sum_{w \mid v} \mathrm{bind}_{z \in b_w} \mathrm{nthRoots}_{f(w/v)}(z)$ (weak automorphic induction), together with their universal quantifications over all eigenforms `Eigen f` / `Eigen e`. *Variant* of Arthur--Clozel base change and automorphic induction allowing real-shifted isobaric sums $D, Y$ (`RealIsobaricSum`) at the weak stage before unitarity (`D.Unitary`, shifts $= 0$) is deduced via `FiniteFibres` and `WhittakerExponentBound`.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.WeakTransferTowers.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.WeakTransferTowers.{WeakLiftsCompose, WeakInductionsCompose, St_hLI}` (`Towers:12`, `:13`; `PrimeDegreeStep:19`): transitivity of `HasL` and `HasWeakInductions` in scalar towers $F \subseteq E \subseteq K$, and derivation of `HasL F E \land HasWeakInductions F E` for any prime-degree Galois extension $E/F$ over a field $F$ satisfying `Reach F` under `PrimeInduction` and `PrimeBaseChange`.
- `GeneralLinearForms.WeakTransferTowers.{EqualIsobaricSumsPoleOrders, TwistedWeakInductionPoleOrder}` (`EqualIsobaricSums:10`; `UnramifiedCharacters:20`): cofinite Satake equality of two shifted isobaric sums forces exact equality of their shifted local Godement--Jacquet rational-zeta orders $\sum_i o_i(z q_v^{x_i}) = \sum_j o'_j(z q_v^{x'_j})$ at *every* finite place $v$, and similarly across $p$-adic fibres for weak inductions twisted by unramified Hecke characters.

**Uses and used by.** Imports `T510` (4 edges), `T540` (2), `T494`, `T509`, `T570`, `T662`, `T651`, `T519`, `T487`, `T638`. Imported by `T004 Proofs` (19 edges), `T597 SolubleTowers` (3), `T510 Background` (2), `T521`, `T616`, `T681`, `T682`, `T563`, `T557`.

**Results fed.** All 6 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T585 `AutomorphicForms.GeneralLinear.SpinorDefinitions` (1 file, 115 lines, 60 declarations)

**What it builds.** Constructs an explicit $2^n \times 2^n$ matrix realization (`SpinorGL R n := GL (Fin (2^n)) R`) of the split general spin groups $\mathrm{GSpin}_{2n}$ ($d = \mathrm{false}$, type $D_n$) and $\mathrm{GSpin}_{2n+1}$ ($d = \mathrm{true}$, type $B_n$) over any commutative ring $R$, together with their Siegel maximal parabolic $P = M N$ (`ParabolicCoordinates d n R`) whose Levi factor $M \cong \mathbb{G}_m \times \mathrm{GL}_n$ acts on the Siegel unipotent radical via $\bigwedge^2(\mathrm{std})$ when $d = \mathrm{false}$ and $\mathrm{Sym}^2(\mathrm{std}) \oplus \mathrm{std}$ when $d = \mathrm{true}$! It also defines the local parahoric lattice filtration `Kv \theta r`, Gindikin--Karpelevich root factors `fac`, and the global period matrix-coefficient pairing `TranslatedInnerProduct`.

**Main objects.**

- `GeneralLinearForms.SpinorDefinitions.SpinorMatrix R n`, `fM R i`, `eM R i`, `pM R n`, `SpinorNormaliser d n R`, `lv h`, `RadicalRoot d n`, `nn x`, `pp a` (`SpinorDefinitions.Defs:12`, `:17`, `:20`, `:22`, `:27`, `:34`, `:35`, `:44`, `:53`): exterior-algebra basis indexed by $\mathrm{Finset}(\mathrm{Fin}\,n) \simeq \mathrm{Fin}(2^n)$ with vacuum $\emptyset = \mathrm{oo}(n)$, fermionic creation/annihilation matrices $f_i, e_i = f_i^\top$ and parity $p_M = (-1)^{|I|}$, the Clifford normalizer subgroup preserving $\{e \cdot x + f \cdot y + t p_M\}$ ($t = 0$ when $d = \mathrm{false}$), the Siegel Levi embedding $\mathrm{lv} : \mathrm{GL}_n(R) \to \mathrm{GL}_{2^n}(R)$ (`\bigwedge^\bullet h`), the Siegel radical root set $\{(i,j) : i < j \lor (i = j \land d = \mathrm{true})\}$, the 2-step nilpotent radical $\mathrm{nn}(x)$ (abelian skew-symmetric when $d = \mathrm{false}$, Heisenberg-like skew-symmetric + vector when $d = \mathrm{true}$), and parabolic coordinates $\mathrm{pp}(x, z, h) = \mathrm{nn}(x)\cdot z I_{2^n}\cdot \mathrm{lv}(h)$. *New* self-contained $2^n \times 2^n$ Clifford-matrix construction of $\mathrm{GSpin}_{2n}$ and $\mathrm{GSpin}_{2n+1}$ avoiding any general reductive-group or Chevalley-group formalization!
- `GeneralLinearForms.SpinorDefinitions.wall \alpha`, `Kv \theta r g`, `IsSec`, `fac \theta q b \alpha`, `TranslatedInnerProduct \varphi \varphi' y` (`Defs:64`, `:90`, `:98`, `:106`, `:111`): injective base-$3$ positive-root wall heights $3^{n-i} + 3^{n-j}$, degree-weighted parahoric lattice subgroups `Kv \theta r` ($\theta \in \{0, 1\}$), spherical Siegel induced sections, local Gindikin--Karpelevich root factors (producing $(1 - b_i b_j / q)/(1 - b_i b_j)$ for $i < j$ and $(1 + \sqrt{q} b_i)(1 - b_i/\sqrt{q})/(1 - b_i^2)$ on the short root $i = j$ when $\theta = 1$), and global matrix coefficients $\mathrm{per}_0(h \mapsto \varphi(h y)\overline{\varphi'(h)})$. *New* explicit base-3 chamber filtration for Langlands' $\mathrm{Sym}^2$ and $\bigwedge^2$ constant-term computation.

**Main theorems.** *(Definition-only module: `0` `theorem` declarations and `0` `Prop`-theorem stubs in-topic; the algebraic and local integral theorems on these objects are stated in `T591 SpinorGroup` and `T602 LocalSphericalIntegrals` and proved in `T004 Proofs`.)*

**Uses and used by.** Imports `T617 SmoothVectors` (1 edge). Imported by `T004 Proofs` (1 edge) and `T591 SpinorGroup` (1 edge), and transitively re-exported across `T020`, `T004`, `T602`, `T603`, `T515` (`kv` has 1,082 references and `RadicalRoot` 209 references).

**Results fed.** Its single module lies in the import closure of 16+ `Results.*` theorems via `T591`, `T602`, `T360`, and `T004`.

---

### T586 `AutomorphicForms.GeneralLinear.WhittakerRays` (2 files, 113 lines, 36 declarations)

**What it builds.** Defines cuspidal equivalence classes `InCuspidalClass f \varphi`, local Whittaker rays `Ray v f \alpha` along powers of $\mathrm{diag}(\varpi_v^j, I_{n-1})$, and rational local Godement--Jacquet order functions `HasRationalZetaIntegral v f o`, and formulates the fundamental non-archimedean local bounds and identities at *every* (including ramified) finite place $v$: strict $< 1/2$ exponent bound $\mathrm{ht}_v(\alpha) < 1/2$ (`St_half`), rationality of local Godement--Jacquet integrals against truncated trace characters (`St_o0`), exact pole-ray correspondence $o(z) > 0 \iff \mathrm{Ray}_v(f, z)$ while $o(z) < 0 \implies \mathrm{ht}_v(z) > 1/2$ (`St_o1`), sub-rank Iwahori-exponent decomposition $o(z) = \mathrm{mult}_z(\alpha) - \mathrm{mult}_{z/q_v}(\alpha) - \mathrm{mult}_z(p)$ (`St_o4`), and multiplicativity under weak Rankin--Selberg products (`St_mul`, `IwahoriExponentsMultiply`).

**Main objects.**

- `GeneralLinearForms.WhittakerRays.InCuspidalClass f \varphi`, `IsWhittakerRayAt v c \Phi \alpha y`, `Ray v f \alpha`, `AA c S a \Phi`, `HasRationalZetaIntegral v f o` (`WhittakerRays.Defs:13`, `:24`, `:28`, `:29`, `:46`): level-$M$ cusp forms $\varphi$ sharing cofinite Satake parameters with $f$; geometric progression $W_c(\Phi)(y \cdot \mathrm{diag}(\varpi^j, I_{n-1})) q_v^{j(n-1)/2} = \alpha^j W_c(\Phi)(y)$ for all $j \in \mathbb{N}$; existence of a class vector realizing ray $\alpha \neq 0$; moderate-growth level-$M$ automorphic functions with nonvanishing Whittaker coefficient at $1$; and rational identity $Q(q_v^{-s}) Z_v(\mathbf{1}_{\|x\|\le R}\psi_v(\mathrm{tr}\,x), \varphi, s, g) = P(q_v^{-s})\varphi(g)$ for $R \gg 0$ with $o(z) = \mathrm{ord}_{z^{-1}}(Q) - \mathrm{ord}_{z^{-1}}(P)$. *New* elementary replacement for Bernstein--Zelevinsky Jacquet-module and supercuspidal-support theory at ramified places!

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.WhittakerRays.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.WhittakerRays.{St_half, St_o0, St_o1, St_o4}` (`Statement:32`, `:46`, `:47`, `:51`): every Whittaker ray $\alpha$ of any cusp form $f$ at any finite place $v$ satisfies $\mathrm{ht}_v(\alpha) < 1/2$ (ramified Jacquet--Shalika $< q_v^{1/2}$ bound!); every eigenform $f$ has a rational local zeta order function $o : \mathbb{C} \to \mathbb{Z}$ whose poles ($o(z) > 0$) are precisely the Whittaker rays of $f$ at $v$, whose forced numerator zeros ($o(z) < 0$) lie strictly outside $\mathrm{ht}_v(z) \le 1/2$, and which decomposes as $o(z) = \mathrm{mult}_z(\alpha) - \mathrm{mult}_{z/q_v}(\alpha) - \mathrm{mult}_z(p)$ with $|\alpha| \le f.n$ (equality $\iff$ `HasIwahoriExponents v f \alpha`).
- `GeneralLinearForms.WhittakerRays.{FunctionForSumOfSystems, St_mul}` (`Statement:34`, `:53`): sum of two `AA c S` systems is realized by an `AA c S (a + b)` function (via `T521 EisensteinSums`), and weak product against an Iwahori-exponent form $d$ convolves the rational zeta order $o$ of $c$ with the Iwahori exponents $\beta$ of $d$: $\sum_i o'_i(z q_v^{W.x_i}) = \sum_{b \in \beta} o(z / b)$.

**Uses and used by.** Imports `T510 Background` (2 edges) and `T505 GodementJacquet` (1). Imported by `T004` (3 edges), `T509` (2), `T521` (2), `T607`, `T507`, `T551`, `T487`, `T540`, `T515`, `T570` (`act` has 858 references and `InCuspidalClass` 447 references).

**Results fed.** Both modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T591 `AutomorphicForms.GeneralLinear.SpinorGroup` (1 file, 105 lines, 18 declarations)

**What it builds.** Formulates the algebraic and topological structure theorems (`Rel`, `LeviEmbeddingProperties`, `WeylElementProperties`, `UnipotentElementProperties`, `ParabolicSubgroupProperties`, `Rot`, `St_cell`, `St_wall`) for the $2^n \times 2^n$ Clifford/spinor group `SpinorNormaliser R n d` constructed in `T585 SpinorDefinitions`, providing the Bruhat decomposition, root-subgroup commutator calculus, and base-$3$ positive-root wall filtration required for Langlands' Gindikin--Karpelevich constant-term evaluation of $\bigwedge^2$ and $\mathrm{Sym}^2$ Euler factors in `T602`.

**Main objects.**

- `GeneralLinearForms.SpinorGroup.Rel R n`, `LeviEmbeddingProperties R n`, `WeylElementProperties R n`, `UnipotentElementProperties R n d`, `ParabolicSubgroupProperties R n d`, `Rot R n d` (`SpinorGroup.Statement:10`, `:23`, `:38`, `:49`, `:67`, `:83`): structured `Prop` records verifying CAR/Clifford relations $e_i f_j + f_j e_i = \delta_{i,j}$, exterior-degree block-diagonal action of $\mathrm{lv}(h)$ with $\mathrm{lv}(\mathrm{diag}(t))_{I,I} = \prod_{i \in I} t_i$, Weyl conjugation $w_0 \cdot \mathrm{lv}(h) = (\det h)\,\mathrm{lv}(h^{-\top})\, w_0$, 2-step nilpotent multiplication $\mathrm{nn}(x)\mathrm{nn}(y) = \mathrm{nn}(x + y + \mathrm{br}(x,y))$ with $\mathrm{GL}_n$-conjugation action `(h v, h S h^\top)`, Siegel parabolic characterization by vanishing first row outside $(\emptyset, \emptyset)$, and rank-one $\mathrm{SL}_2$ root triples `ro`/`mm`/`tor`. *New* explicit matrix verification of all Chevalley/Bruhat axioms for $\mathrm{GSpin}_{2n}$ and $\mathrm{GSpin}_{2n+1}$ inside $\mathrm{GL}_{2^n}(R)$.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.SpinorGroup.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.SpinorGroup.{St_rel, AllLeviEmbeddingProperties, AllWeylElementProperties, St_nn, AllParabolicSubgroupProperties, St_cell}` (`Statement:18`, `:37`, `:48`, `:61`, `:77`, `:78`): holds over every commutative ring $R$ (and every field $K$ for the open Siegel Bruhat cell $g = \mathrm{pp}(a)\mathrm{nb}(x) \iff g_{\emptyset,\emptyset} \neq 0$).
- `GeneralLinearForms.SpinorGroup.{St_comm, St_wall}` (`Statement:93`, `:95`): injectivity and evenness of `wall \alpha = 3^{n-i} + 3^{n-j} \in (0, 2\cdot 3^n]`, closure of positive-root subgroups at threshold `wall \alpha` under conjugation by the opposite root subgroup `nb (Pi.single \alpha x)`, and the exact $\rho$-shift identity $c_N(\mathrm{wall}\,\alpha, i) + c_N(\mathrm{wall}\,\alpha, j) + 1 + i + j = 2n - 2 + d$.

**Uses and used by.** Imports `T585 SpinorDefinitions` (1 edge). Imported by `T004 Proofs` (12 edges) and `T602 LocalSphericalIntegrals` (1).

**Results fed.** Its single module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T592 `AutomorphicForms.GeneralLinear.JacquetShalikaBound` (3 files, 104 lines, 18 declarations)

**What it builds.** Formulates the Jacquet--Shalika (1981) universal unramified Satake unitarity and $< q_v^{1/2}$ bound (`SatakeParameterBoundAllNumberFields`, proving `JacquetShalikaSatakeUnitarity k`: $\bar{a}^{-1} = a$ and $|z|^2 < q_v$ for all $z \in a$ at every unramified place $v$ of every cusp form over every number field $k$), together with quadratic base change of Hecke characters (`QuadraticBaseChange`). The proof unfolds the diagonal $L^2$-Whittaker integral $\int \|W_1(\varphi)(g)\|^2 w(\mathrm{lastRow}(g)) e^{\sigma \log|\det g|} d\mathrm{qm}_0$ via Parseval on $(\mathbb{A}_k / k)^n$ to a theta-sum integral over $\mathrm{GL}_n(k)\backslash\mathrm{GL}_n(\mathbb{A}_k)$ having a simple pole $P / (\sigma - 1)$ as $\sigma \to 1^+$, forcing convergence at $\sigma = 1$ of the single-place Pieri series $\sum_{j \ge 0} |s_a(j,0,\dots,0)|^2 q_v^{-j} < \infty$!

**Main objects.**

- `GeneralLinearForms.JacquetShalikaBound.UnfoldedWhittakerSquareIntegral \varphi \tau M F E \sigma`, `QuadraticExtensionData₂ \kappa \sigma S S'` (`ParsevalUnfolding:16`; `QuadraticBaseChange:13`): partial $L^2$-Whittaker Mellin integral on $E \subseteq \mathrm{GL}_n(\mathbb{A}_k)$ against a nonnegative archimedean bump $F$ vanishing at $0$, and quadratic field-extension data $(k'/k, \kappa, \sigma)$ packaging quadratic reciprocity `QuadLaw k' \kappa S` and automorphy of the quadratic character $\kappa$. *Same* classical Jacquet--Shalika (1981, *Amer. J. Math.* 103) $L^2$-Whittaker unfolding integral.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.JacquetShalikaBound.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.JacquetShalikaBound.{CuspidalWhittakerSquareUnfolding, SmallDeterminantPartPole, LocalFactorPieriBound, SatakeBoundOfPieriSummable, SatakeParameterBoundAllNumberFields}` (`ParsevalUnfolding:29`; `Estimates:11`, `:16`, `:24`, `:26`): Parseval unfolding of $\int \|W_1(\varphi)\|^2 w(\mathrm{lastRow}(g)) \rho(\log|\det g|) d\mathrm{qm}_0$; asymptotic $P/(\sigma - 1) \pm K$ ($P > 0$) on $\{\log|\det g| < 0\}$ vs.\ $O(1)$ on $\{\log|\det g| \ge 0\}$ for $1 < \sigma \le 2$; cancellation of $(1 - \sigma)^{-1}$ between `UnfoldedWhittakerSquareIntegral` at $\varphi$ and a comparison cusp form $\varphi_2$ leaving $\sum_{j \ge 0} \|s_a(j,0,\dots,0)\|^2 q_v^{-\sigma j} \le C$ uniformly as $\sigma \to 1^+$; and hence $|z|^2 < q_v$ for all $z \in a$.

**Uses and used by.** Imports `T635 Group01` (1 edge), `T545 RankinSelbergIntegrals` (1), `T510 Background` (1). Imported by `T004 Proofs` (68 edges) and `T597 SolubleTowers` (1).

**Results fed.** All 3 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T593 `AutomorphicForms.GeneralLinear.LaplaceEigenvalues` (2 files, 100 lines, 33 declarations)

**What it builds.** Formulates the archimedean Casimir/Laplace eigenvalue theory (`CasimirOperator`, `AdelicEigenfunctions`) bridging weak invariant differential eigenvalue condition `LapAt` on $\mathrm{GL}_n(\mathbb{R})$ to smooth Maass cusp forms `MaassFn N' l \varphi'` (`St_Lap := ClassicalForms.LastLap`) and deducing Selberg's $\mathrm{GL}_n$ Laplace eigenvalue lower bound $\lambda \ge \frac{n^3 - n}{24}$ (`CuspidalLaplaceEigenvalueBound`, feeding `Results.ramanujan_selberg`).

**Main objects.**

- `GeneralLinearForms.LaplaceEigenvalues.om f`, `ep`, `sy \psi`, `IsSphericalBoundedCuspidal` (`CasimirOperator:12`; `AdelicEigenfunctions:17`, `:19`, `:27`): the quadratic Casimir element $\Omega f(x) = \sum_{a,b} E_{a,b} E_{b,a} f(x)$ on $\mathrm{GL}_n(\mathbb{R})$, orientation-reversing diagonal reflection $\mathrm{ep} = \mathrm{diag}(-1, 1, \dots, 1)$, $O(n)$-symmetrization $\mathrm{sy}(\psi)(x) = \psi_+(x) + \psi_+(x \cdot \mathrm{ep})$ across $\det \gtrless 0$ components, and $\mathrm{SO}(n)$-spherical bounded continuous adelic cusp functions on $\mathrm{GL}_n(\mathbb{A}_{\mathbb{Q}})$. *Same* classical Harish-Chandra / Selberg symmetric-space Laplacian on $\mathrm{GL}_n(\mathbb{R}) / (\mathbb{R}_{>0} \cdot O(n))$.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.LaplaceEigenvalues.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.LaplaceEigenvalues.{InfinitesimalCharacterLaplaceEigenvalue, St_cl, St_sq}` (`CasimirOperator:16`; `AdelicEigenfunctions:48`; `CasimirOperator:14`): any function with Capelli infinitesimal character $l$ satisfies `LapAt` with eigenvalue $\lambda_n(l) = \frac{n^3 - n}{24} - \frac{1}{2}\sum_{z \in l} z^2$; when $l$ is conjugate-imaginary ($-\bar{l} = l$), $\sum_{z \in l} z^2 \in \mathbb{R}$ satisfies $\sum_{z \in l} z^2 \le \sum_{z \in l} (\mathrm{Re}\,z)^2$, so purely imaginary $l$ ($\mathrm{Re}\,z = 0$) gives $\sum z^2 \le 0$ and $\lambda_n(l) \ge \frac{n^3 - n}{24}$ (which equals $1/4$ for $n = 2$!).
- `GeneralLinearForms.LaplaceEigenvalues.{St_Lap, CuspidalLaplaceEigenvalueBound}` (`CasimirOperator:34`, `:35`): every classical weak Laplace cusp eigenfunction `LapFn N c \varphi` on $\mathrm{GL}_n(\mathbb{R})$ shares its eigenvalue $c = \lambda_n(l)$ with a smooth Maass cusp form `MaassFn N' l \varphi'` (via $L^2$-Lipschitz equicontinuity `EigenfunctionTranslateLipschitzBound` and adelic spherical eigenform extraction), and purely imaginary archimedean parameters imply $c \in \mathbb{R}$ with $c \ge (n^3 - n)/24$.

**Uses and used by.** Imports `T481 ArchimedeanModels` (2 edges), `T558 ClassicalMaassForms` (1), `T509` (1), `T510` (1), `T505` (1). Imported by `T004 Proofs` (28 edges) and `T020 NumberFields` (1).

**Results fed.** Both modules lie in the import closure of 16+ `Results.*` theorems (directly supplying `GeneralLinearForms.Main.Laplace` for `Results.ramanujan_selberg`!) via `T360 EveryPlace` and `T004 Proofs`.

---

### T597 `AutomorphicForms.GeneralLinear.SolubleTowers` (6 files, 92 lines, 7 declarations)

**What it builds.** Formulates helper lemmas (`GeneralLinearForms.SolubleTowerLemmas`) for ascending weak base change and weak automorphic induction along solvable Galois extensions $K/F$ (`SolubleInduction`, `DegreeOneLifts`, `BadPlaces`), flattening nested real-shifted isobaric sums (`ShiftedIsobaricSumsCombine`), and equating local rational Godement--Jacquet pole orders across weak inductions and twisted Mackey double-coset decompositions (`InductionPoleOrders`, `TwistedLiftPoleOrders`).

**Main objects.**

- `GeneralLinearForms.SolubleTowerLemmas.SolubleExtensionInduction`, `WeakInductionPoleOrderSum`, `TwistedLiftInductionPoleOrders` (`SolubleInduction:10`; `InductionPoleOrders:11`; `TwistedLiftPoleOrders:9`): structural induction principle reducing any solvable Galois extension $K/F$ along a subnormal prime-degree series $F = k_0 \subset \dots \subset k_r = K$, local rational-zeta order additivity $\sum_i o'_i(z q_v^{Y.x_i}) = \sum_{w \mid v} o_w(z^{f(w/v)})$ under weak induction $Y = \mathrm{Ind}_E^F(e)$, and local order equality $\sum_{j,a} o_{Z_j,a}(z q_v^{x_{j,a}}) = \sum_{m,i} o_{W_m,i}(z q_v^{Y.x_m + W_m.x_i})$ comparing $\mathrm{Ind}_E^F(\mathrm{BC}_{E/F}(f) \otimes \mu)$ against $\mathrm{Ind}_E^F(\mu) \boxtimes f$ (the projection formula!). *Same* classical projection formula $\mathrm{Ind}_E^F(\mathrm{Res}_E^F(\pi) \otimes \mu) \cong \pi \boxtimes \mathrm{Ind}_E^F(\mu)$ tracked at the level of ramified local Godement--Jacquet rational-zeta orders.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 7 `Prop` signatures are proved in `T004 Proofs.SolubleTowers.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.SolubleTowerLemmas.{SolubleExtensionInduction, ShiftedIsobaricSumsCombine, WeakInductionPoleOrderSum, TwistedLiftInductionPoleOrders}` (loci above): proves solvable-tower induction from degree-$1$ and prime-degree Galois steps, flattening of finite sums of shifted `RealIsobaricSum`s, and the ramified local Godement--Jacquet order identities for weak induction and the projection formula.

**Uses and used by.** Imports `T583 WeakTransferTowers` (3 edges), `T557 ProductsFromTransfers` (3), `T575`, `T592`, `T563`, `T679`, `T540`, `T521`. Imported by `T004 Proofs` (12 edges), `T575` (1), `T557` (1), `T673` (1), `T563` (1).

**Results fed.** 5 of its 6 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T598 `AutomorphicForms.GeneralLinear.EulerProductPoles` (2 files, 89 lines, 20 declarations)

**What it builds.** Formulates the abstract Satake-semiring pole and height calculus (`DirichletSeriesPoles`, `ClosedFamilyPoleOrders`) over any `CuspFormTheory` $\Theta$ satisfying `Θ.Ok` (closure rules + Rankin--Selberg simple-pole axiom `G3`): logarithmic-derivative Dirichlet-series pole orders on $[1, \infty)$, sesquilinear trace orthogonality and strong multiplicity one (`St_pair`, `StrongMultiplicityOneParameters`), Asai vs.\ quadratic-base-change local factor decomposition (`St_asai`), linear independence of shifted cuspidal trace systems in a `ClosedCuspFamily` (`St_indep`), constancy across places $v \notin S$ of the Satake exponent height profile $h \subset (-1/2, 1/2)$ (`ClosedFamilyHeightsConstant`, `St_lev`), and the formal tensor-product pole valuation `St_ord`.

**Main objects.**

- `GeneralLinearForms.EulerProductPoles.EulerProductRules k`, `PowerSumTensorRules` (`DirichletSeriesPoles:15`, `:36`): algebraic rules for partial Euler products $\prod_{v \notin S} E_v(q_v^{-s})^{-1}$ and Newton power sums of `ten`, `sym2`, `exteriorSquareParameters`, and twisted Asai parameters `asP a x y`, including $(x^j - y^j)\sum_{z \in a} z^{2j} = \sum_{w \in \mathrm{asP}(a,x,y)} w^j - \sum_{w \in \mathrm{asP}(a,y,x)} w^j$. *Same* classical representation-ring power-sum identities for $\mathrm{GL}_n(\mathbb{C})$.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.EulerProductPoles.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.EulerProductPoles.{St_pair, StrongMultiplicityOneParameters, St_indep}` (`DirichletSeriesPoles:49`, `:51`; `ClosedFamilyPoleOrders:12`): for any $\Theta$ with `Θ.Ok`, the log-derivative series $\sum_{p \notin S} \mathrm{ps}_1(a, p)\overline{\mathrm{ps}_1(b, p)} (\log q_p) Q_p^{-s}$ has simple-pole residue $1$ at $s = 1$ if $a =_S b$ and $0$ otherwise; cofinite equality implies equality at all $v \notin S$ (strong multiplicity one in $\Theta$!); and the shifted power-sum functions $C.\mathrm{fn}(x, c)(p) = Q_p^x \mathrm{ps}_1(c, p)$ of any `ClosedCuspFamily` are $\mathbb{C}$-linearly independent!
- `GeneralLinearForms.EulerProductPoles.{ClosedFamilyHeightsConstant, St_lev, St_term}` (`ClosedFamilyPoleOrders:17`, `:19`, `:21`): inside a closed tensor-product family $C$ (where all symmetric/tensor powers decompose into shifted cuspidal summands of `< 1/2` Satake exponent!), **every** member $c \in C.B$ has a place-independent multiset of Satake logarithmic heights $\log|z|/\log q_v = h$ for all $v \notin S$! (And since a bounded closed set of heights cannot expand under tensor powers unless $l = 0$, this directly forces $l = 0$, i.e.\ unramified Ramanujan $|z| = 1$, once a closed tensor family exists!)

**Uses and used by.** Imports `T640 NumberFieldPlaces` (1 edge). Imported by `T004 Proofs` (22 edges), `T634 IsobaricUniqueness`, `T691`, `T608`, `T641`, `T683`, `T545`.

**Results fed.** Both modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T599 `AutomorphicForms.GeneralLinear.DeterminantOperators` (3 files, 86 lines, 22 declarations)

**What it builds.** Defines the embedding-indexed holomorphic Cayley determinant differential operator $D_\sigma = \det(\partial_{\sigma, (a,c)})$ (`Dsg \sigma`) acting on smooth functions $b : E_\infty^{n^2} \to \mathbb{C}$ over $E_\infty = k \otimes_{\mathbb{Q}} \mathbb{R}$ for any real or complex embedding $\sigma : k \hookrightarrow \mathbb{C}$, computes its Fourier-transform multiplier $(2\pi i)^n \sigma(\det u)$, and defines weak archimedean infinitesimal characters `WAt` / `HasWeakInfinitesimalCharacter` via the polynomial shift action of `MatrixDetOperator` on local Godement--Jacquet integrals.

**Main objects.**

- `GeneralLinearForms.DeterminantOperators.sS \sigma x`, `uS \sigma c`, `dS \sigma p b`, `Dsg \sigma b`, `WAt j \varphi l`, `HasWeakInfinitesimalCharacter \varphi l` (`DeterminantOperators.Defs:12`, `:16`, `:20`, `:22`, `:29`, `:32`): coordinate projection $s_\sigma : E_\infty \to \mathbb{C}$ and section $u_\sigma : \mathbb{C} \to E_\infty$ (handling real places and conjugate pairs of complex places uniformly via $d_\sigma \in \{1, 2\}$), Wirtinger-style partial derivative $d_\sigma(p) = (\partial_{u_\sigma(1)} - i \partial_{u_\sigma(i)})/d_\sigma$, the $n \times n$ determinant differential operator $D_\sigma$, and the weak Capelli identity $Z_{\mathrm{GJ}}^L(\varphi, \det(\partial)\beta, x + e_1) = (-1)^n \prod_{z \in l_\sigma} (r_A(x) + z) Z_{\mathrm{GJ}}^L(\varphi, \beta, x)$ for $C_c^\infty(\mathrm{GL}_n(\mathbb{K}))$ test functions $\beta$. *New* distributional/weak formulation of Capelli infinitesimal characters requiring zero smoothness assumptions on $\varphi$!

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.DeterminantOperators.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.DeterminantOperators.{DeterminantOperatorFourier, DeterminantOperatorSmoothCommute}` (`FourierSupportCommutation:10`, `:12`): for $b \in C_c^\infty(E_\infty^{n^2})$, $D_\sigma b \in C_c^\infty(E_\infty^{n^2})$ with $\mathrm{supp}(D_\sigma b) \subseteq \mathrm{supp}(b)$, $[D_\sigma, D_{\sigma'}] = 0$, and $\widehat{D_\sigma b}(u) = (2\pi i)^n s_\sigma(\det u)\, \widehat{b}(u)$.

**Uses and used by.** Imports `T481 ArchimedeanModels` (1 edge). Imported by `T004 Proofs` (13 edges) and `T575 CayleyRelation` (2).

**Results fed.** All 3 modules lie in the import closure of 16+ `Results.*` theorems via `T575`, `T360`, and `T004`.

---

### T601 `AutomorphicForms.GeneralLinear.KernelsHeckeCharacters` (3 files, 82 lines, 15 declarations)

**What it builds.** Formulates three general-number-field analytic and class-field-theoretic tools: (1) `SmoothingKernels` (symmetric compactly supported level-$M$ adelic smoothing kernels `Ker M \alpha` over *arbitrary* number fields $k$, without totally-real $O(m)$-conjugation constraints, proving Godement's $L^\infty \leftarrow L^1(\mu_0)$ bound and existence of joint unramified spherical Hecke eigenforms in finite-dimensional invariant level-$M$ cuspidal spaces `JointHeckeEigenformExists`); (2) `PrescribedLocalBehaviour` (Chevalley's congruence-unit theorem `ChevalleyCongruencePrime` producing prime-order Hecke characters trivial at infinity taking a prescribed $N$-th root of unity $\zeta$ at $v \in S$ and $1$ on $S \setminus \{v\}$, `St_ch0`); and (3) `LocalCharacterExtension` (Dirichlet-regulator extension of any finite-order local character $\xi : k_v^\times \to \mathbb{C}^\times$ to a global idele class character $\theta$, `LocalCharacterExtendsOfCancellation`).

**Main objects.**

- `GeneralLinearForms.KernelsHeckeCharacters.Ker M \alpha`, `logAbsInfinitePlaces x` (`SmoothingKernels:12`; `LocalCharacterExtension:10`): non-negative symmetric $C_c$ smoothing kernel $\alpha : \mathrm{GL}_m(\mathbb{A}_k) \to \mathbb{R}$ of finite level $M$ with $C^\infty$-type $N$-th finite-difference bounds at infinity (omitting the $O(m)$-conjugation axiom of `T528`), and the logarithmic Minkowski vector $(\log|x|_w)_{w \mid \infty}$ on global units. *Same* classical Godement convolution kernel and Chevalley--Grunwald--Wang unit-congruence tools.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.KernelsHeckeCharacters.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.KernelsHeckeCharacters.{JointHeckeEigenformExists, St_ch0, LocalCharacterExtendsOfCancellation}` (`SmoothingKernels:35`; `PrescribedLocalBehaviour:12`; `LocalCharacterExtension:18`): existence of a joint unramified spherical Hecke cusp eigenform in any nonzero finite-dimensional centre- and Hecke-stable level-$M$ cuspidal subspace over any number field $k$; existence of an infinity-trivial Hecke character separating a single prime $v \in S$ by a prime-order root of unity $\zeta$; and global Hecke-character extension of any finite-order local multiplicative character at $v$.

**Uses and used by.** Imports `T540 IwahoriForms` (1 edge), `T515 LocalZetaFunction` (1), `T528 ConverseTheoremPreliminaries` (1). Imported by `T004 Proofs` (15 edges), `T563` (1), `T607` (1), `T558` (1), `T020` (1).

**Results fed.** All 3 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T602 `AutomorphicForms.GeneralLinear.LocalSphericalIntegrals` (1 file, 82 lines, 19 declarations)

**What it builds.** Formulates the local Gindikin--Karpelevich constant-term integral on the $2^n \times 2^n$ Clifford/spinor group `SpinorNormaliser (k_v) n d` (`T585`, `T591`) at a non-archimedean place $v$, evaluating $\int F(w_0 \cdot \mathrm{nn}(x))\, dx$ for Siegel-parabolic spherical sections $F$ with both hyperspecial compact level $\theta = 0$ and twisted parahoric level $\theta = 1$ (`GindikinKarpelevichBorel`, `GindikinKarpelevichZonal`). When $d = \mathrm{false}$ ($\mathrm{GSpin}_{2n}$), the integral produces the ratio of **exterior-square** Euler factors $\det(I - \bigwedge^2(a) q_v^{-s-1}) / \det(I - \bigwedge^2(a) q_v^{-s})$; when $d = \mathrm{true}$ ($\mathrm{GSpin}_{2n+1}$), comparing $\theta = 0$ and $\theta = 1$ isolates the **symmetric-square** Euler factor $\det(I - \mathrm{Sym}^2(a) q_v^{-s-1}) / \det(I - \mathrm{Sym}^2(a) q_v^{-s})$!

**Main objects.**

- `GeneralLinearForms.LocalSphericalIntegrals.KvApi v n d \theta`, `HasGindikinKarpelevichIntegral d \kappa \theta b F` (`LocalSphericalIntegrals.Statement:19`, `:71`): open-compact parahoric grading properties of `Kv \theta r` on `SpinorNormaliser (k_v) n d`, and the exact evaluation of the Siegel opposite-unipotent integral $\int_{\mathrm{RadicalRoot}(d,n) \to k_v} F(w_0 \cdot \mathrm{nn}(x))\, dx$ as $\frac{\det(I - r_d(b)/q_v)}{\det(I - r_d(b))}$ times $1$ (for $\theta = 0$) or $\kappa \prod_{z \in b} z^{-1} \frac{1 + \sqrt{q_v} z}{1 + z/\sqrt{q_v}}$ (for $\theta = 1$, $d = \mathrm{true}$). *New* parahoric $\theta \in \{0, 1\}$ variant of the Langlands--Shahidi Gindikin--Karpelevich formula separating $\mathrm{Sym}^2$ from the standard $L$-factor on $\mathrm{GSpin}_{2n+1}$!

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.LocalSphericalIntegrals.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.LocalSphericalIntegrals.{IwasawaDecompositionLocal, St_step, St_chain, RootFactorProduct, GindikinKarpelevichZonal}` (`Statement:33`, `:49`, `:57`, `:67`, `:77`): local Iwasawa decomposition $g = \mathrm{pp}(a)\kappa$ in `SpinorNormaliser`; single-wall rank-one $p$-adic geometric-series integration (`St_geo`) multiplying `F(1)` by `fac \theta q_v b \alpha` while advancing the chamber threshold $\mathrm{wall}(\alpha) - 1 \to \mathrm{wall}(\alpha) + 1$; iterated Fubini/shear integration across all roots in `RadicalRoot d n`; and extension from regular Borel spherical vectors to arbitrary zonal spherical functions $\omega$ (`Zon \varpi a \omega`) with Satake multiset $a$.

**Uses and used by.** Imports `T591 SpinorGroup` (1 edge). Imported by `T004 Proofs` (17 edges) and `T686 PeriodLemmas` (1).

**Results fed.** Its single module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T603 `AutomorphicForms.GeneralLinear.MatrixZetaIntegrals` (1 file, 82 lines, 23 declarations)

**What it builds.** Formulates the global Godement--Jacquet matrix-coefficient functional equation (`St_P`), adelic $n \times n$ matrix Poisson summation (`MatrixPoissonSummation`), Tamagawa unramified zonal zeta evaluation (`TamagawaUnramifiedZeta`), and deep Dirichlet-character twisting data `TwistingDatum` (`St_T`). By twisting the matrix test function at a finite set of places $S$ by a deeply ramified character (`AdelicMatrixTestFunction N a b`) so that both $\Phi$ and $\widehat{\Phi}$ vanish on singular matrices $\{x \in M_n(\mathbb{A}_k) : \det x_v = 0\}$ at some $v \in S$, it eliminates all singular boundary terms from $M_n(k)$ Poisson summation (`\sum_{\gamma \in \mathrm{GL}_n(k)}`), giving an *entire* global Godement--Jacquet zeta function!

**Main objects.**

- `GeneralLinearForms.MatrixZetaIntegrals.TwistingDatum S N a \chi`, `AdelicMatrixTestFunction N a b`, `Vec S M a \varphi`, `IsMatrixCoefficient S M a f` (`MatrixZetaIntegrals.Statement:14`, `:19`, `:25`, `:32`): idele class character $\chi$ of conductor $N$ on $S$ matching $\chi(y) = \psi(a_{\mathrm{fin}}(y - 1))$ near $1$ with $\|a_v N_v^2\|_v = 1$; shifted congruence matrix bump around $I_n$ twisted by $\overline{\psi(a_{\mathrm{fin}}\,\mathrm{tr}(X - I))}$; bounded continuous level-$M$ automorphic vector $\varphi$ with Satake parameters $a$ off $S$; and its global matrix coefficient $f(y) = \langle R_y \varphi, \varphi\rangle$. *Same* classical Godement--Jacquet (1972) matrix-coefficient zeta integral equipped with a *new* deep-character Gauss-sum shift killing all singular-determinant terms on both sides of Poisson summation.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.MatrixZetaIntegrals.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.MatrixZetaIntegrals.{MatrixPoissonSummation, St_P, TamagawaUnramifiedZeta}` (`Statement:49`, `:59`, `:68`): when $\Phi \in C_c(M_n(\mathbb{A}_k))$ and $\widehat{\Phi}$ both vanish whenever $\det(x_v) = 0$ at one place $v$, $\sum_{\gamma \in \mathrm{GL}_n(k)} \Phi(h^{-1}\gamma g) = e^{n(\log|\det h| - \log|\det g|)} \sum_{\gamma \in \mathrm{GL}_n(k)} \widehat{\Phi}((g^{-1}\gamma h)^\top)$, yielding the global functional equation pairing $\langle R_y \varphi, \varphi\rangle \chi(\det y)$ against its conjugate under $y \mapsto y^\top$ and $\rho(t) \mapsto \rho(-t) e^{n t}$; at unramified places $v \notin S$, summing a zonal spherical function $\omega$ over integral matrices $M_n(\mathcal{O}_{k_v}) \cap \mathrm{GL}_n(k_v) / K_v$ evaluates to $\det(I - a_v q_v^{(n-1)/2} X)^{-1}$.

**Uses and used by.** Imports `T661 HighlyRamifiedCharacters` (1 edge). Imported by `T004 Proofs` (16 edges), `T515 LocalZetaFunction` (1), `T618 SphericalZetaIntegral` (1), `T651 UniformDecay` (1).

**Results fed.** Its single module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T604 `AutomorphicForms.GeneralLinear.RankinSelbergExplicitLevels` (1 file, 80 lines, 20 declarations)

**What it builds.** Formulates explicit finite-place unipotent cutoff and compact-character averaging operators (`SingleColumnCutOperator`, `FiniteTranslateCutOperator`, `St_mu`) at bad places $S$ for moduli $M$ below the inverse different (`IsModulusBelowDifferent S M`), controlling the congruence-level growth $M \mapsto M^{5^m}$ when preparing factorizable Whittaker test weights $a_1, b_1$ for the $\mathrm{GL}_{m+1} \times \mathrm{GL}_m$ converse theorem (`ZetaIntegralLargeRealPart`, `ZetaIntegralFiniteParts₂`).

**Main objects.**

- `GeneralLinearForms.LevelCuts.IsModulusBelowDifferent S M`, `CompactMultiplicativeCharacter S M X \chi M_1`, `IsNonnegativeFiniteZetaSum S a \kappa z`, `IsWeightOperatorOnPlaces S M N \chi B \mu u_0` (`RankinSelbergExplicitLevels.Statement:22`, `:23`, `:34`, `:59`): modulus $M$ supported on $S \neq \emptyset$ with $\|M_v\|_v \|D_v\|_v < 1$ on $S$; compact congruence subgroup $X \subset \mathrm{GL}_m(\mathbb{A}_k^S)$ carrying a character $\chi$ agreeing with $\psi(\sum y_{i,i+1})$ on unipotents and nontrivial on $K_u$-conjugates of $\mathrm{diag}(t I_i, I_{m-i})$; finite non-negative Dirichlet sums $\sum_j c_j a(y_j)\kappa(y_j) e^{(s-1/2)\log|\det y_j|}$ ($c_j \ge 0$); and finitely supported group-algebra weight operators $\mu \in \mathbb{C}[\mathrm{GL}_{m+1}(\mathbb{A}_k)]$ producing dual Whittaker weights $(a_1, b_1)$ with vanished column means at $u_0 \in S$ and bounded $\log|\det h| \le -(m(m+1)\cdot 2 \cdot 5^m)\ln N$. *New* explicit level-$M^{5^m}$ ramified test-vector calculus for Cogdell--Piatetski-Shapiro converse theorems.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.RankinSelbergExplicitLevels.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.LevelCuts.{St_cut, St_mu, ZetaIntegralFiniteParts₂}` (`Statement:39`, `:63`, `:75`): constructs unipotent cutoff data of level $M^{5^m}$ and `IsWeightOperatorOnPlaces` for any deep `TwistingDatum S N a \chi`, and factors both sides $(Z_A(s), Z_B(s))$ of the global $\mathrm{GL}_{m+1} \times \mathrm{GL}_m$ converse-theorem zeta integrals into finite non-negative exponential sums $(z_a(s), z_b(s))$ times the partial Euler products $(\Lambda^S(s), {\Lambda'}^S(s))$ times the archimedean local integrals.

**Uses and used by.** Imports `T494 ArchimedeanConverse` (7 edges), `T621 LocalLevelBound` (1), `T521 EisensteinSums` (1), `T516 ArchimedeanRankinSelberg` (1). Imported by `T004 Proofs` (15 edges) and `T649 RankinSelbergFunctionalEquation` (1).

**Results fed.** Its single module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T607 `AutomorphicForms.GeneralLinear.ClassAdmissibility` (3 files, 73 lines, 15 declarations)

**What it builds.** Formulates the Hilbert-space inner-product, irreducibility, and finite-level admissibility properties of a cuspidal equivalence class `InCuspidalClass f` (`ClassInnerProduct`, `ConjugateVectorLocalFactor`, `ConvolutionEigenspaces`). Most notably, it proves topological irreducibility / non-orthogonality of translates $\exists x \in \mathrm{GL}_{f.n}(\mathbb{A}_k),\, \langle R_x \varphi, \psi\rangle_{\mu_0} \neq 0$ for any two forms $\varphi, \psi$ in the same cuspidal class (`St_no`): if all translates of $\varphi$ were orthogonal to $\psi$, `OrthogonalTranslatesRankinSelbergData` constructs a self-pair Rankin--Selberg integral $L^S(s, A \times \bar{A})$ with vanishing period pairing $\mathrm{per}_0(w(\cdot y)\bar{\varphi}') = 0$, contradicting the nonvanishing residue at $s = 1$ via `T551 ForcedZeros.St_rs1`!

**Main objects.**

- `GeneralLinearForms.ClassAdmissibility.ad \mu`, `ClassInnerProductProperties` (`ClassInnerProduct:12`, `:17`): the $*$-involution $\mu^*(g) = \overline{\mu(g^{-1})}$ on $\mathbb{C}[\mathrm{GL}_n(\mathbb{A}_k)]$, and $G(\mathbb{A}_k)$-unitarity and strict positivity `ip \varphi \varphi \neq 0` of the $\mu_0(k, f.n)$ inner product on `InCuspidalClass f`. *Same* classical unitary pre-Hilbert structure on an automorphic cuspidal representation.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.ClassAdmissibility.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ClassAdmissibility.{St_no, LevelPreservingAnnihilation, ClassVectorFiniteLevelSpan}` (`ClassInnerProduct:22`, `:23`; `ConvolutionEigenspaces:17`): for any $\varphi, \psi$ in `InCuspidalClass f`, some right translate of $\varphi$ has nonzero inner product with $\psi$ (`St_no`, giving strong multiplicity one / irreducibility of `InCuspidalClass f`!); consequently any $S$-supported level-$M$-preserving group-algebra annihilator of $\mathrm{spn}_S(\varphi)^M$ annihilates *every* level-$M$ vector $\psi$ in the class, and finite-level $S$-spans inside the class are finite-dimensional.

**Uses and used by.** Imports `T586 WhittakerRays` (1 edge), `T505 GodementJacquet` (1), `T601 KernelsHeckeCharacters` (1), `T551 ForcedZeros` (1). Imported by `T004 Proofs` (9 edges), `T515 LocalZetaFunction` (2), `T481 ArchimedeanModels` (1), `T550 RecurrencesAndSeparation` (1).

**Results fed.** All 3 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T608 `AutomorphicForms.GeneralLinear.PrimeOrderCharacters` (2 files, 70 lines, 10 declarations)

**What it builds.** Formulates 3-step quadratic field towers $F \subset K_2 \subset K_4 \subset K_8$ (`Tower8 F`), Chebotarev-style Galois triviality from cofinite degree-$1$ splitting (`St_cheb`, `St_dirKer`) inside an abstract `CuspFormTheory` $\Theta$, polynomial-conductor families of $p^n$ prime-order characters (`St_modp`, `PrimeOrderCharacterFamily₂`) with $\mathrm{lg}(T) \le C(n+1)^A$, and $\delta$-thin prime-power pole isolation (`Thin`, `St_z1`) showing that averaging over $p^n$ prime-order character twists kills the $s = 1$ log-derivative residue of $|\mathrm{ps}_1(c)|^2$ on prime powers $(v, r)$ with $p \nmid r$ while bounding the remaining residue by $\delta \to 0$ (isolating the degree-$1$ prime contribution!).

**Main objects.**

- `GeneralLinearForms.PrimeOrderCharacters.Tower8 F`, `Thin S p f` (`CharacterFamilies:10`, `:32`): extends `Tower F` ($F \subset K_2 \subset K_4$) by a third unramified-at-infinity quadratic step $K_4 \subset K_8$ with square-root character $\eta^2 = \theta$ off $T$; and the $\delta$-thinness property asserting for every $\delta > 0$ a non-negative weight $w \ge 0$ equal to $1$ whenever $p \mid r$ whose weighted log-derivative Dirichlet series has simple-pole residue $\|r\| \le \delta$ at $s = 1$. *New* quantitative $p$-torsion character-sieve tool isolating prime-power exponents $p \mid r$ with polynomial conductor control $\mathrm{lg}(T) \le C(n+1)^A$.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.PrimeOrderCharacters.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.PrimeOrderCharacters.{St_cheb, PrimeOrderCharacterFamily₂, St_z1}` (`CyclotomicExtensions:11`; `CharacterFamilies:28`, `:35`): under `Θ.Ok`, any Galois extension $L/k$ where almost all primes of $L$ have relative inertia degree $1$ satisfies $[L:k] = 1$; for any prime $p$ and $n \in \mathbb{N}$, there exists a multiset $J$ of $p^n$ order-$p$ characters in $\Theta$ unramified outside $T$ with $\mathrm{lg}(T) \le C(n+1)^A$ whose average over $J$ is $\{0, 1\}$-valued at every $v \notin T$; and consequently $|\mathrm{ps}_1(C.\mathrm{sys}(c))|^2$ is `Thin S p` for every prime $p$ (so prime powers $r > 1$ contribute zero to the $s = 1$ pole!).

**Uses and used by.** Imports `T598 EulerProductPoles` (1 edge) and `T666 TwistsAndConjugates` (1). Imported by `T004 Proofs` (8 edges), `T695 ClosedFamilies` (1), `T519 InducedSystems` (1), `T637 SatakeSystems` (1), `T528 ConverseTheoremPreliminaries` (1).

**Results fed.** Both modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T609 `AutomorphicForms.GeneralLinear.GammaPoleCount` (1 file, 68 lines, 24 declarations)

**What it builds.** Formulates the archimedean $\Gamma_{\mathbb{R}}/\Gamma_{\mathbb{C}}$ pole-counting combinatorics (`St_box`, `RealParameterPoleCombinatorics`) and totally-real / CM quadratic-extension converse inequalities (`ConverseForIsobaricSum`, `St_main`, `TrivialZerosOfPartialLFunction`, `St_th`, `RealParameterRealisedByLowRankForm`, `St_top`) that force half-integrality and additivity of archimedean Langlands parameters (`RealParametersOfLiftsAndBaseChange`, `ExponentsAdditiveHalfIntegral`, `St_R3`, `St_W2`). It compares the unit-shifted parameter multiset $Y + \mathrm{shR}(Y, -1)$ against the rank-$2$ box-tensor $Y \boxplus \{(1, 1/2), (-1, 1/2)\}$, whose $\Gamma$-factor ratios agree (`pR (withUnitShift Y) = pR (bxF Y)`) while their pole counts differ by exact multiplicity `(tR Y p).count (0, -s)`.

**Main objects.**

- `GeneralLinearForms.GammaPoleCount.ArchimedeanParameterMultiset`, `IsSymmetricInOpenHalfStrip`, `orb`, `withUnitShift`, `bxF`, `O2`, `Env` (`GammaPoleCount.Statement:12`--`:36`): multisets in $\mathbb{Z} \times \mathbb{C}$ representing real archimedean $(\mathrm{sign}, \mu)$ parameters; sign-symmetric multisets with $|\mathrm{Re}(\mu)| < 1/2$; the sign-orbit $\{t, (-t_1, t_2)\}$; the unit shift $Y + (Y - 1)$ versus box product `tR Y {(1, 1/2), (-1, 1/2)}`; the bilateral zero-order analytic-continuation predicate `O2 S b X` on $\mathrm{Re}(s) > 0$ with lower-bounded analytic orders at $\mathrm{Re}(s) \ge 1/2$; and the CM-over-totally-real quadratic test environment `Env` ($[K:F] = 2$, odd quadratic character $\eta$ satisfying `QuadLaw K \kappa T`). *New* combinatorial $\Gamma_{\mathbb{R}}$-pole separation gadget replacing full real Arthur-- Shelstad orbital-integral transfer by rank-$2$ dihedral test forms $\Theta$ (`Θ.n \le 2`) and $\Gamma_{\mathbb{R}}$ duplication identities.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.GammaPoleCount.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.GammaPoleCount.{St_box, RealParameterPoleCombinatorics, ConverseForIsobaricSum, St_top, RealParametersOfLiftsAndBaseChange}` (`Statement:41`, `:43`, `:51`, `:61`, `:62`): establishes $\mathrm{pc}(\mathrm{tR}(\mathrm{withUnitShift}\,Y, p), s) = \mathrm{pc}(\mathrm{tR}(\mathrm{bxF}\,Y, p), s) + \mathrm{mult}_{(0, -s)}(\mathrm{tR}(Y, p))$; separates any pair $x \in C(\tau_0), y \in D(\tau_0)$ summing to $(0, -s_0)$ ($\mathrm{Re}(s_0) \ge 1/2$) by an auxiliary parameter family $Y$; deduces $\mathrm{mult}_{(0,-s)}(R(\tau)) \le \mathrm{pc}(\mathrm{lsm}(mm, P, \tau), s)$ and the strict lower bound $\mathrm{Re}(x_2) > -1/4$ (`St_top`) for almost-everywhere tempered cusp forms over totally real fields $[F:\mathbb{Q}] > 1$; and concludes `HalfIntegralAtInfinity F` and `ExponentsAddAndHalfIntegral`.

**Uses and used by.** Imports `T510 Background` (1 edge), `T494 ArchimedeanConverse` (1), `T631 SelbergClass` (1). Imported by `T004 Proofs` (10 edges) and `T360 EveryPlace` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T610 `AutomorphicForms.GeneralLinear.DirichletAnalysis` (2 files, 67 lines, 14 declarations)

**What it builds.** Formulates general analytic tools for generalized Dirichlet series $\sum_p f(p) Q(p)^{-s}$ ($Q(p) > 1$) and entire functions of finite order (`SeriesAndEntireFunctions`, `DividingOutZeros`): factoring out finite zero sets of entire functions (`St_fac`), ultrafilter Cesàro-type Dirichlet means along $s = 1 + \frac{1}{n+1}$ via `hyperfilter ℕ` (`ul`, `mean`, `UltrafilterLimitRules`, `DirichletMeanRules`, `St_mean`), Landau's oscillation theorem for non-negative Dirichlet series (`St_landau`), calculus of simple poles at $s = 1$ (`PoleOn`, `DirichletSeriesPoleRules`, `St_pole`), Jensen zero-counting bounds of order $\kappa$ (`St_cnt`), and order-$2$ growth bounds on $\Gamma_{\mathbb{R}}(s)^{\pm 1}$ (`GammaRealUpperBound`, `GammaRealInverseBound`).

**Main objects.**

- `GeneralLinearForms.DirichletAnalysis.PoleOn Q I f a`, `ul u`, `mean Q f`, `Z A ρ` (`SeriesAndEntireFunctions:10`--`:16`): existence of a function $g$ analytic on $I \subset \mathbb{R}$ such that $\sum_p f(p) Q(p)^{-x} = g(x) + a/(x - 1)$ for sufficiently large $x \in \mathbb{R}$; the `hyperfilter ℕ` limit `((hyperfilter ℕ).map u).lim` in $\mathbb{R}_{\ge 0}\cup\{\infty\}$; the non-archimedean-friendly Abelian mean $\mathrm{ul}\big(n \mapsto \frac{1}{n+1}\sum_p f(p) Q(p)^{-(1 + 1/(n+1))}\big)$; and the analytic zero order `analyticOrderNatAt A ρ`. *Variant* of classical Ikehara--Wiener / Abelian residue means: using a fixed nonprincipal ultrafilter `hyperfilter ℕ` makes `mean Q` genuinely $\mathbb{R}_{\ge 0}$-linear on *all* non-negative sequences $f : \iota \to \mathbb{R}_{\ge 0}$ even when $\lim_{\sigma \to 1^+} (\sigma - 1)\sum f(p)Q(p)^{-\sigma}$ does not converge!

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.DirichletAnalysis.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.DirichletAnalysis.{St_landau, St_mean, St_pole, St_cnt, St_fac}` (`SeriesAndEntireFunctions:26`, `:30`, `:43`, `:45`; `DividingOutZeros:10`): proves Landau's theorem (a non-negative generalized Dirichlet series analytic on $(\sigma, \infty)$ converges on $(\sigma, \infty)$), identifies `mean Q f` with the residue $a \in \mathbb{R}_{\ge 0}$ whenever `PoleOn Q [1, ∞) f a` holds, establishes Jensen's zero-multiplicity bound $\sum_{\rho \in T} Z(P, \rho) \le C M (1 + r)^\kappa$ on $\|s - c\| \le r$ when $\|P(s)\| \le \exp(M(1+\|s-c\|)^\kappa)$ and $\|P(c)\| \ge e^{-M}$, and divides out $\prod_{\rho \in T} (w - \rho)^{Z(A, \rho)}$ holomorphically.

**Uses and used by.** Imports `T510 Background` (1 edge). Imported by `T004 Proofs` (11 edges), `T661 HighlyRamifiedCharacters` (1), `T662 SatakeUniqueness` (1), `T510 Background` (1).

**Results fed.** Both modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T613 `AutomorphicForms.GeneralLinear.MirabolicExpansion` (1 file, 66 lines, 16 declarations)

**What it builds.** Formulates the Piatetski-Shapiro--Shalika mirabolic Fourier unfolding tower $p = n-1, n-2, \dots, 0$ on $\mathrm{GL}_n(\mathbb{A}_k)$ (`CoefficientOperatorProperties`, `St_co1`, `St_co2`, `CoefficientColumnMeanZero`, `CoefficientFourierRelation`, `CoefficientSatakeParameters`), abstract unfolding towers and half-towers (`Tow`, `Half`, `St_chain`, `ProductOfCoefficientTowers`, `St_half`, `TowerCharacterTwist`, `AsaiCoefficientTower`), and the unramified Shintani--Pieri Whittaker factorization at level $p = 0$ (`Base`, `St_fac`, `St_base`).

**Main objects.**

- `GeneralLinearForms.MirabolicExpansion.CoefficientOperatorProperties k n c`, `Tow A`, `Half c a`, `Base c D S t` (`MirabolicExpansion.Statement:11`, `:30`, `:35`, `:40`): contractivity $\|L\| \le 1$, right-translation equivariance, central-character preservation, and recursive column-Fourier step `co c (p - 1) \varphi = step c p (co c p \varphi)` of the partial Whittaker-coefficient operators `co c p`; measurable towers $A_p : \mathrm{GL}_m(\mathbb{A}_k) \to \mathbb{C}$ ($0 \le p < m$) invariant under rational unipotents from row $p$ and satisfying the unipotent-quotient integral relation `Rel p` (`St_chain` collapses $\int A_{m-1} \rho(\log|\det|) \, d\mathrm{qm}_{m-1} = \int A_0 \rho(\log|\det|) \, d\mathrm{qm}_0$); continuous $\psi(c\,\mathrm{sup}_p(y))$-equivariant half-towers whose product `a p g * b p g` for opposite characters $(+1, -1)$ forms a `Tow` (`ProductOfCoefficientTowers`); and conductor-calibrated diagonal basepoints $t \in ((\mathbb{A}_k)^\times)^n$ matching the global different idele $D$ off $S$. *Same* classical Shalika--Piatetski-Shapiro mirabolic Fourier expansion and Rankin--Selberg unfolding tower, packaged as norm-$\le 1$ bounded operators on `AdelicBoundedContinuous k n`.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.MirabolicExpansion.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.MirabolicExpansion.{St_co1, St_co2, CoefficientFourierRelation, St_chain, ProductOfCoefficientTowers, AsaiCoefficientTower, St_fac, St_base}` (`Statement:17`, `:18`, `:24`, `:43`, `:46`, `:52`, `:56`, `:60`): proves that every nonzero cusp form $\varphi \neq 0$ has nonzero bottom Whittaker functional $\mathrm{co}_{c,0}(\varphi) \neq 0$ ($c \neq 0$); collapses global Rankin--Selberg and Asai integrals from row $m - 1$ to the Whittaker quotient measure $\mathrm{qm}(k, m, 0)$; and evaluates $\mathrm{co}_{c,0}(\varphi)(\mathrm{diag}(t)\,\iota_v(\mathrm{diag}(\varpi^l))\,g) = q_v^{-\langle \rho, l\rangle} s(l)\, \mathrm{co}_{c,0}(\varphi)(\mathrm{diag}(t)g)$ where $s : \mathbb{Z}^n \to \mathbb{C}$ satisfies the `Pieri a s` recurrence (`T623`).

**Uses and used by.** Imports `T555 ReductionTheory` (1 edge). Imported by `T004 Proofs` (12 edges), `T528 ConverseTheoremPreliminaries` (1), `T617 SmoothVectors` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T616 `AutomorphicForms.GeneralLinear.ExactTransfers` (1 file, 61 lines, 29 declarations)

**What it builds.** Upgrades cofinite / weak automorphic transfers (weak products `WPr`, `WeakInduction`, `WeakBaseChange`) to *exact* local-at-every-place transfers matching both archimedean infinitesimal characters and ramified/unramified finite-place Iwahori/Satake parameters (`IsobaricParameterRules`, `InductionInfinitesimalCharacters`, `St_hlP`, `BaseChangeInfinitesimalCharacters`, `GaloisLiftInfinitesimalCharacters`, `St_fin`, `WeakInductionLocalParameters`, `WeakLiftLocalParameters`, `WeakTransfersAreExact`, `SolubleTowerExactTransfer`, `AllFieldsExactTransfer`).

**Main objects.**

- `GeneralLinearForms.ExactTransfers.Mx g`, `HasIsobaricInfinitesimalCharacter₂ \gamma L`, `IsUnramifiedCharacterData \kappa s`, `HasIwahoriParameters Y v a` (`ExactTransfers.Statement:15`--`:18`): canonical maximal-spherical representatives `Mx g` of a cuspidal equivalence class `Same f g` carrying all Satake and infinitesimal-character data of every member of the class (`St_max`); isobaric pairing of a Satake system $\gamma$ with an archimedean infinitesimal-character tuple $L : (k \hookrightarrow \mathbb{C}) \to \mathrm{Multiset}(\mathbb{C})$; unramified Hecke-character data $(\kappa, s)$ separating complex embeddings (`UnramifiedCharactersWithExponents`); and Iwahori exponent multisets $\sum_i \alpha_i$ of a `RealIsobaricSum` $Y$ at $v$. *Same* classical local-global compatibility of automorphic induction, base change, and Rankin--Selberg products at all places, proved here by combining Iwahori exponent bounds (`|ht v z| < 1/2` implies sphericality via Casselman--Shalika `St_CS`: if $x \neq q_v y$ for all $x, y \in \alpha$, then `HasIwahoriExponents v f \alpha` upgrades to spherical `Sat v g.\varphi \alpha`!) with separating unramified twists.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.ExactTransfers.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ExactTransfers.{St_CS, InductionInfinitesimalCharacters, BaseChangeInfinitesimalCharacters, St_fin, WeakTransfersAreExact, SolubleTowerExactTransfer, AllFieldsExactTransfer}` (`Statement:24`, `:36`, `:39`, `:48`, `:54`, `:57`, `:58`): proves the non-ratio Iwahori-to-spherical criterion `St_CS` ($\alpha_i \neq q_v \alpha_j \implies \exists g \sim f,\, \mathrm{Sat}_v(g, \alpha)$); computes exact archimedean infinitesimal characters of weak induction ($\sum_{\tau'|_k = \tau} L(\tau')$), tensor products ($L(\tau) + L'(\tau)$), and base change ($L(\tau|_k)$); upgrades any unitary isobaric sum with $|h_v(z)| < 1/2$ Iwahori parameters to exact spherical Satake parameters (`St_fin`); and concludes `ExactnessOfWeakTransfers`, `ExactTransfersOverSolubleTowers`, and `ExactTransfersOverAllFields`.

**Uses and used by.** Imports `T510 Background` (1 edge), `T557 ProductsFromTransfers` (1), `T583 WeakTransferTowers` (1), `T573 TemperedEverywhere` (1). Imported by `T004 Proofs` (17 edges), `T639 TemperedCorollaries` (3), `T325 Assembly` (2), `T677 LiftsWithoutProducts` (1), `T672 TemperedSphericalParameters` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems (and `Mx` / `HasIsobaricInfinitesimalCharacter₂` are directly duplicated in `Challenge.lean`).

---

### T617 `AutomorphicForms.GeneralLinear.SmoothVectors` (1 file, 61 lines, 12 declarations)

**What it builds.** Formulates right-translation representation properties on `AdelicBoundedContinuous k n` (`RightTranslationProperties`, `AllRightTranslationProperties`, `LevelEigenspaceClosed`), Dixmier--Malliavin / convolution smoothing preserving nonvanishing Whittaker values (`St_smooth`), rapid-decay gauge estimates on partial mirabolic Fourier coefficients (`SmoothFunctionGaugeEstimates`), compactly supported $C^\infty$ test-vector families along `EE k` last rows (`IsSmoothTestVectorFamily`, `SmoothVectorFamilyExistence`) and finite-place unipotent-averaging cutoffs (`Mean`, `St_kf`), plus Siegel-set reduction (`SiegelSetReduction`) and rapid decay of smooth cusp forms (`CuspidalFunctionDecay`).

**Main objects.**

- `GeneralLinearForms.SmoothVectors₃.RightTranslationProperties k n`, `IsSmoothTestVectorFamily X h V \varphi \varepsilon v`, `Mean X S M T` (`SmoothVectors.Statement:11`, `:31`, `:42`): isometric right-translation action `RightTranslationOperator₂` commuting with archimedean Sobolev seminorms `pN N`; $C^\infty_c((\mathbb{R} \otimes_{\mathbb{Q}} k)^m, V)$ families $v$ vanishing at $0$, matching $\mathrm{co}_{c,0}(\varphi)$ at the last row of $1$, and supported mod unipotents in an $\varepsilon$-ball around $1$; and finite convex combinations $T = \sum_j c_j R_{y_j}$ ($\sum \|c_j\| \le 1$) of $S$-supported unipotent right translates refining congruence levels from $M$ to $M^e$ (`St_kf`). *Same* classical smooth-vector and Siegel-set rapid-decay theory on $\mathrm{GL}_n(k)\backslash\mathrm{GL}_n(\mathbb{A}_k)$, tailored to mirabolic Rankin--Selberg test families.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.SmoothVectors.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.SmoothVectors₃.{LevelEigenspaceClosed, St_smooth, SmoothFunctionGaugeEstimates, SmoothVectorFamilyExistence, St_kf, SiegelSetReduction, CuspidalFunctionDecay}` (`Statement:17`, `:20`, `:22`, `:47`, `:49`, `:55`, `:57`): proves closedness of Hecke-level eigenspaces $V(\eta, S, a, S', M)$, existence of a smooth vector $\varphi'$ of global modulus $M$ with $\mathrm{co}_{c,0}(\varphi')(g) \neq 0$ whenever $\mathrm{co}_{c,0}(\varphi)(g) \neq 0$, polynomial decay $\prod_{p \le i < n-1} (1 + \|(t_i/t_{i+1})_\infty\|)^{-N}$ of $\mathrm{co}_{c,p}(\varphi)$, Siegel-set reduction of $\mathrm{GL}_n(\mathbb{A}_k)$, and $\mathcal{O}(e^{N \log|\det g|})$ rapid decay of smooth cusp forms on vectors with lattice intersection in `box 1`.

**Uses and used by.** Imports `T613 MirabolicExpansion` (1 edge). Imported by `T004 Proofs` (4 edges), `T528 ConverseTheoremPreliminaries` (1), `T545 RankinSelbergIntegrals` (1), `T585 SpinorDefinitions` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T618 `AutomorphicForms.GeneralLinear.SphericalZetaIntegral` (3 files, 60 lines, 6 declarations)

**What it builds.** Formulates the unramified $p$-adic Godement--Jacquet integral evaluation (`CompleteSymmetricFunctions`, `TamagawaSum`, `ZetaIntegral`): the $n$-fold power-series inverse of `eulerFactorPolynomial \beta X ^ n` via iterated complete homogeneous symmetric polynomials `hsn` (`CompleteSymmetricPowerSeries`), Tamagawa's zonal Hecke sum over integral matrices of determinant valuation $j$ (`TamagawaSumSpherical`), the spherical local Godement--Jacquet zeta integral against $\mathbf{1}_{M_N(\mathcal{O}_v)}$ (`SphericalGodementJacquetIntegral`), and existence of ordered Iwahori exponents realising any spherical Satake multiset (`UnramifiedEigenformOrderedSatake`).

**Main objects.**

- `GeneralLinearForms.SphericalZetaIntegral.hsn e m n j`, `hZ b t` (`CompleteSymmetricFunctions:14`; `TamagawaSum:11`): $n$-fold convolution power of the complete symmetric functions $h_j$ built from elementary symmetric polynomials $e_1, \dots, e_m$, and $\mathbb{Z}$-indexed complete homogeneous symmetric polynomial $h_t(b)$ (zero for $t < 0$). *Same* classical Tamagawa--Godement--Jacquet unramified matrix-zeta generating-series coefficients.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.SphericalZetaIntegral.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.SphericalZetaIntegral.{CompleteSymmetricPowerSeries, TamagawaSumSpherical, SphericalGodementJacquetIntegral, UnramifiedEigenformOrderedSatake}` (`CompleteSymmetricFunctions:18`; `TamagawaSum:15`; `ZetaIntegral:14`, `:16`): proves $(\sum_{j \ge 0} h_j^{(n)}(\beta) X^j) \det(I - X\,\mathrm{diag}(\beta))^n = 1$ for $\|X\| C < 1$; evaluates $\sum_{x \in M_N(\mathcal{O}_v) \cap \mathrm{GL}_N / K_v,\, v(\det x)=j} W(gx) = q_v^{j(N-1)/2} h_j(a) W(g)$ on spherical functions; proves $\det(I - q_v^{-s}\mathrm{diag}(\beta))\, Z_v(\mathbf{1}_{M_N(\mathcal{O}_v)}, \varphi, s)(g) = \mathrm{vol}\cdot \varphi(g)$ for $\mathrm{Re}(s) > \sigma$; and lifts any spherical Satake parameter $\beta$ of an eigenform $e$ to an ordered Iwahori list $\alpha$ with $(\alpha : \mathrm{Multiset}\,\mathbb{C}) = \beta$.

**Uses and used by.** Imports `T494 ArchimedeanConverse` (2 edges), `T540 IwahoriForms` (1), `T570 WhittakerExponentBound` (1), `T662 SatakeUniqueness` (1), `T510 Background` (1), `T603 MatrixZetaIntegrals` (1), `T507 EigenvectorFromZeros` (1), `T481 ArchimedeanModels` (1), `T529 JacquetFunctionals` (1). Imported by `T004 Proofs` (7 edges), `T577 ClassicalHecke` (1), `T020 NumberFields` (1), `T638 ComplexPlaces` (1), `T563 SphericalVectors` (1), `T642 StandardFunctionalEquation` (1).

**Results fed.** All 3 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T619 `AutomorphicForms.GeneralLinear.BoundedCoefficients` (2 files, 58 lines, 14 declarations)

**What it builds.** Formulates the quantitative single-finite-place Ramanujan / matrix-coefficient bootstrap (`OneFinitePlace`, `EigenvalueToEigenform`) that converts an almost-everywhere exponent bound $\delta \in [0, 1/2)$ (`Bdd f \delta`) plus `WPr k` and `T1F k` into a uniform local matrix-coefficient bound $\|c(h)\| \le C\, \Xi(h)\, \mathrm{nd}(h)^\sigma$ ($\sigma > \delta$), $L^p$-integrability at $p = 2/(1 - 2\delta)$ on $\mathrm{SL}_{m+1}(k_v)$, and the exact Iwahori $U_{v,i}$-eigenvalue bound $\|c\| \le q_v^{i(m+1-i)/2} q_v^{\min(i, m+1-i)\delta}$ at *every* finite place $v$ (`St_end`, `St_bd`, `St_Bd`).

**Main objects.**

- `GeneralLinearForms.BoundedCoefficients.nd g`, `MajorantWithLpBound d \Xi`, `GdD \delta v w`, `PtD \delta v \varphi_0 h` (`OneFinitePlace:13`--`:24`): the projective matrix norm $\mathrm{nd}(g) = (\sum_{a,b} \|g_{a,b}\|)^{m+1} / \|\det g\|$; Harish-Chandra spherical majorants $\Xi$ controlling compact-set integrals of torus-bounded Whittaker functions and belonging to $L^p(\mathrm{SL}_{m+1}(K))$ whenever $2 < p(1 - 2\sigma)$; and torus-decay predicates $\mathrm{GdD}(\delta), \mathrm{PtD}(\delta)$ on local Whittaker models. *New* quantitative $\delta$-interpolated Harish-Chandra $\Xi \cdot \mathrm{nd}^\sigma$ majorant scheme bridging $\delta > 0$ toward-Ramanujan bounds and $\delta = 0$ temperedness (`T653`).

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.BoundedCoefficients.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.BoundedCoefficients.{UEigenvalueOnEigenform, ExistsFinitePlaceXiFunction, LocalFunctionalEquation₂, St_coef, St_end, St_bd, St_Bd}` (`EigenvalueToEigenform:10`; `OneFinitePlace:26`, `:30`, `:37`, `:39`, `:41`, `:42`): promotes any $U_{v,i}$-eigenvalue on a cusp form to a full Hecke eigenform; uses the $\mathrm{GL}_{m+1} \times \mathrm{GL}_m$ local functional equation against an almost-everywhere tempered rank-$m$ form to force zero-freeness of the correlation series $\mathrm{cf}_v(w, w')$ on $|X| < q_v^{1/2 - \delta}$; deduces $\Xi \cdot \mathrm{nd}^\sigma$ matrix-coefficient decay and $\|c\| \le q_v^{i(m+1-i)/2 + \min(i, m+1-i)\delta}$; and concludes `FinitePlaceBoundOfAlmostEverywhere k` and `LastBd`.

**Uses and used by.** Imports `T510 Background` (1 edge) and `T573 TemperedEverywhere` (1). Imported by `T004 Proofs` (9 edges), `T639 TemperedCorollaries` (2), `T677 LiftsWithoutProducts` (1).

**Results fed.** `OneFinitePlace` lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T621 `AutomorphicForms.GeneralLinear.LocalLevelBound` (1 file, 57 lines, 20 declarations)

**What it builds.** Formulates the non-archimedean Jacquet--Piatetski-Shapiro--Shalika conductor-level theorem (`OrderBoundsLevel`) without building full smooth admissible representation theory of $\mathrm{GL}_n(k_v)$: it relates the Laurent valuation cutoff `Ord c a` ($c(-a) \neq 0$ and $c(e) = 0$ for $e < -a$) of the local Godement--Jacquet scalar zeta coefficients $c : \mathbb{Z} \to \mathbb{C}$ to the existence of a nonzero mirabolic-congruence vector $\varphi$ in `InCuspidalClass f` fixed by the last-row congruence subgroup $\Gamma_1(\varpi_v^a)$ (`HasLevelAlong v (finitePlaceEmbedding v) (\varpi^a) \varphi`), together with a level-lowering operator $\nu \in \mathbb{C}[\mathrm{GL}_n(k_v)]$ preserving the global Whittaker functional `co (\pm 1) 0` away from $v$.

**Main objects.**

- `GeneralLinearForms.LocalLevelBound.Ord c a`, `Row v t x`, `IsFixedByLastRowCongruence v t j \Phi`, `IR v t`, `TruncatedCornerCharacter v t \rho`, `IsWhittakerNormalForm v \varpi c \Phi` (`LocalLevelBound.Statement:12`--`:21`): minimal Laurent order $-a$ of $c : \mathbb{Z} \to \mathbb{C}$; the mirabolic last-row congruence condition $\|x_{m,b} - \delta_{b,m}\|_v \le \|t\|_v$; its integral matrix indicator `IR v t` and conjugate-transpose Fourier dual `TruncatedCornerCharacter v t \|\delta\|_v` (`LevelTestFunctionTransforms`); and Whittaker normal form (`IsSmallerCompactInvariant v \Phi` with $\mathrm{co}_{c,0}(\Phi)(y \cdot \mathrm{up}(\mathrm{diag}(\varpi^l))) = 0$ for all $l \neq 0$). *New* direct Fourier-duality proof of the JPSS newvector level bound using `IR` and `TruncatedCornerCharacter` inside the local Godement--Jacquet functional equation (`LocalFunctionalEquationAtLevel`, `St_pol`, `St_drop`).

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.LocalLevelBound.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.LocalLevelBound.{LocalFunctionalEquationAtLevel, St_nf, St_inj, St_k1, St_drop, St_one, OrderBoundsLevel}` (`Statement:25`, `:31`, `:33`, `:35`, `:45`, `:47`, `:52`): puts any $v$-level vector into Whittaker normal form without altering $\mathrm{co}_{c,0}$ off $v$ (`St_nf`); proves injectivity of $\mathrm{GL}_m(k_v)$-restriction of $\mathrm{co}_{c,0}$ on the local span $\mathrm{spn}_{\{v\}}(\varphi)$ (`St_inj`, Kirillov injectivity!); drops last-row congruence level $\varpi t' \to t'$ whenever the top-corner Fourier integral vanishes (`St_drop`); matches the exact conductor exponent `Ord c (N + (m+1)d)` (`St_one`); and proves `OrderBoundsLevel`.

**Uses and used by.** Imports `T642 StandardFunctionalEquation` (1 edge), `T515 LocalZetaFunction` (1), `T550 RecurrencesAndSeparation` (1). Imported by `T004 Proofs` (13 edges), `T020 NumberFields` (2), `T604 RankinSelbergExplicitLevels` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T622 `AutomorphicForms.GeneralLinear.PoincareParseval` (1 file, 57 lines, 16 declarations)

**What it builds.** Formulates the Poincar\'e-series / Parseval $L^2$-comparison bridge (`AdaptedWeightedL2Inequality`, `St_low0`) at the heart of the archimedean Ramanujan bound (`T573 TemperedEverywhere`): by folding a compactly supported unipotent-equivariant function $A \in C_c(N(\mathbb{A}_k)\backslash \mathrm{GL}_m(\mathbb{A}_k), \psi)$ decorated with three auxiliary finite places $(u_0, u_1, u_2)$ (`AuxiliaryPlaceData`, `IsAdapted₂`, `unipotentSaturationCutoff`) into a Poincar\'e series and expanding it via Bessel/Parseval (`St_par`, `St_prj`) over cuspidal Iwahori-character eigenforms $\varphi$ (which are already known to be almost-everywhere tempered and hence have half-integer archimedean infinitesimal characters!), any weighted $L^2$ differential/Capelli ODE inequality holding on cuspidal densities `Den` transfers verbatim to the *local* unipotent quotient measure `qm k m 0` and archimedean Haar measure $\nu$!

**Main objects.**

- `GeneralLinearForms.PoincareParseval.PlaceFactorProperties P n` (`PoincareParseval.Statement:10`): axioms for a single-place factor split $\mathrm{GL}_n(\mathbb{A}_k) \cong G_{\mathrm{off}} \times \mathrm{GL}_n(K_v)$ (`P.j`, `P.π`, `P.off`) compatible with unipotent superdiagonals `sup 0`, mirabolic embedding `up`, and determinants. *Same* classical place-factorization of $\mathrm{GL}_n(\mathbb{A}_k)$, paired here with a *new* 3-auxiliary-place Poincar\'e-series Parseval transfer (`ExistsDataOffFiniteSet`, `AdaptedWeightedL2Inequality`): $u_0$ kills non-cuspidal constant terms (`Eqv D.u_0`), $u_1$ projects onto the tempered Iwahori-character sector `IwX D.u_1 D.t D.\xi`, and $u_2$ provides discrete-orbit separation (`St_one`) so folding onto $\mathrm{GL}_m(k)\backslash\mathrm{GL}_m(\mathbb{A}_k)$ is locally isometric!

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.PoincareParseval.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.PoincareParseval.{ExistsDataOffFiniteSet, St_one, St_par, AdaptedWeightedL2Inequality, St_low0}` (`Statement:33`, `:41`, `:43`, `:48`, `:53`): constructs admissible triples $(u_0, u_1, u_2)$ off any finite set $T$ forcing `IwX`-eigenforms to be almost-everywhere tempered; establishes cuspidal Bessel--Parseval completeness (`St_par`); transfers weighted $L^2$ inequalities from cuspidal eigenform pairings to $\mathrm{qm}(k, m, 0)$ (`AdaptedWeightedL2Inequality`); and produces a local unipotent-quotient measure `lam` satisfying `WeightedNormOperatorComparison \nu lam` (`St_low0`) whenever a.e.-tempered rank-$m$ forms have half-integer infinitesimal characters.

**Uses and used by.** Imports `T573 TemperedEverywhere` (1 edge). Imported by `T004 Proofs` (17 edges), `T020 NumberFields` (2), `T573 TemperedEverywhere` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T623 `AutomorphicForms.GeneralLinear.SymmetricFunctions` (1 file, 57 lines, 13 declarations)

**What it builds.** Formulates Schur-function combinatorics via Pieri's rule (`Pieri`, `PieriFunctionUniqueness`), the Cauchy and dual Littlewood--exterior-square generating-series identities (`St_cauchy`, `St_little`), explicit Bruhat/unipotent coset representatives for the Hecke double coset $K_v \mathrm{diag}(\varpi I_i, I_{n-i}) K_v / K_v$ (`St_cos`), the Casselman--Shalika / Shintani explicit formula for unramified Whittaker functions on $\mathrm{GL}_n(k_v)$ (`ShintaniFormula₂`), local Iwasawa decomposition (`LocalIwasawaDecomposition₃`), and Hecke-adjoint Satake duality $a = b.\mathrm{map}(c / \cdot)$ (`St_adj`).

**Main objects.**

- `GeneralLinearForms.SymmetricFunctions.Pieri a s`, `pad n \mu`, `dg t`, `Uni y`, `sup p y`, `twoRhoPairing l` (`SymmetricFunctions.Statement:10`--`:30`): functions $s : \mathbb{Z}^n \to \mathbb{C}$ supported on antitone dominant weights $l_0 \ge l_1 \ge \dots \ge l_{n-1}$ satisfying the elementary-symmetric Pieri shift rule $\sum_{|I|=i} s(l + \mathbf{1}_I) = e_i(a)\, s(l)$ ($0 \le i \le n$); zero-padding of $\mathbb{N}^m$ to $\mathbb{Z}^n$; and the library-wide diagonal matrix constructor `dg` (`1,654` cross-file refs!), upper-unitriangular predicate `Uni` (`1,440` refs!), superdiagonal trace `sup p y = \sum_{a \ge p} y_{a, a+1}` (`721` refs), and Weyl pairing $\langle 2\rho, l\rangle = \sum_{i=0}^{n-1} (n - 1 - 2i) l_i$. *Same* classical Schur polynomials and Shintani Whittaker formula, defined purely through the Pieri difference equation so uniqueness (`PieriFunctionUniqueness`) and Cauchy/Littlewood identities follow by induction without determinant-quotient singular-locus division.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.SymmetricFunctions.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.SymmetricFunctions.{PieriFunctionUniqueness, St_cauchy, St_little, St_cos, ShintaniFormula₂, LocalIwasawaDecomposition₃, St_adj}` (`Statement:17`, `:18`, `:20`, `:32`, `:39`, `:45`, `:47`): proves $\sum_{\mu \in \mathbb{N}^m_{\ge}} s(\mu) t(\mu) X^{|\mu|} \cdot \det(I - X(a \otimes b)) = s(0)t(0)$ (`St_cauchy`, giving the unramified Rankin--Selberg local factor!) and $\sum_{\mu \in \mathbb{N}^n_{\ge}} s(\mu) X^{|\mu|} \cdot \det(I - X a)\det(I - X^2 \bigwedge^2 a) = s(0)$ (`St_little`, giving Bump--Friedberg / Jacquet--Shalika exterior-square factors!); decomposes $K_v \mathrm{diag}(\varpi I_i, I_{n-i}) K_v / K_v$ into $\binom{n}{i}$ cells of size $q_v^{|\{(r < s) : r \in I, s \notin I\}|}$; and proves Shintani's formula that $l \mapsto q_v^{\langle \rho, l\rangle} W(\mathrm{diag}(\varpi^l))$ satisfies `Pieri a`.

**Uses and used by.** Imports `T510 Background` (1 edge). Imported by `T004 Proofs` (5 edges), `T470 BridgeRamanujan` (1), `T574 RankinSelbergDefinitions` (1), `T112 UnramifiedPlaces` (1) (and transitively referenced >4,000 times via `dg`, `Uni`, `sup`).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T626 `AutomorphicForms.GeneralLinear.LabelledPrincipalSeries` (2 files, 53 lines, 11 declarations)

**What it builds.** Formulates ramified principal-series parameters at a finite place $v$ (`Defs`, `Statement`) for cusp forms admitting an induced local model: each entry in $L : \mathrm{List}(\mathrm{CharactersOfLevelTrivialAt}(v, \varpi, t) \times \mathbb{C})$ pairs a finite-level multiplicative character $\xi : k_v^\times \to \mathbb{C}^\times$ normalized by $\xi(\varpi) = 1$ and trivial on $1 + t\mathcal{O}_v$ with its uniformizer eigenvalue $\alpha = \chi(\varpi) \in \mathbb{C}^\times$. It states uniqueness, complex-conjugation duality, unitary symmetry $\overline{\alpha}^{-1}$ (`PrincipalSeriesListUnitarySymmetry`), and exact multiplicativity $L \otimes L'$ across weak Rankin--Selberg products (`WeakProductMembersLabelled`).

**Main objects.**

- `GeneralLinearForms.LabelledPrincipalSeries.CharactersOfLevelTrivialAt v \varpi t`, `HasFullPrincipalSeriesRelations f L`, `GivesTwistPoleOrders f \xi o` (`Defs:12`, `:24`, `:27`): the subgroup of characters $\xi : k_v^\times \to \mathbb{C}^\times$ trivial at $\varpi$ and on $\|x - 1\|_v \le \|t\|_v$; realization of a cusp form $\varphi \sim f$ via a nonzero local function $F$ in the Borel induced model `IsInducedModelOf v (chL L) \varphi F` killed by every local group-algebra annihilator `aJ v m \varphi = 0`; and global character twists $\theta$ matching $\xi^{-1}$ on $k_v^\times$ whose twisted form $f'$ has rational local Godement--Jacquet pole-order profile $o : \mathbb{C} \to \mathbb{Z}$. *Variant* of classical ramified principal-series Langlands parameters $(\xi_i \otimes |\cdot|^{s_i})$: splitting each $k_v^\times$-character via a fixed uniformizer $\varpi$ into $(\xi_i, \alpha_i)$ turns local Rankin--Selberg tensoring into literal product of pairs `x * y` in `CharactersOfLevelTrivialAt \times \mathbb{C}`.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.LabelledPrincipalSeries.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.LabelledPrincipalSeries.{WeakProductMembersLabelled, PrincipalSeriesListUnique, PrincipalSeriesListConj, PrincipalSeriesListUnitarySymmetry}` (`Statement:12`, `:15`, `:16`, `:18`): proves that for any weak product $W$ of $c$ and $d$ carrying full principal-series lists $L, L'$, every summand $W.f_i$ carries a principal-series list $\gamma_i$ with $\sum_i \gamma_i \cdot (1, q_v^{-W.x_i}) = L \times L'$; and establishes uniqueness up to permutation, conjugation $(x_1^{-1}, \bar{x}_2)$, and unitary symmetry $(x_1, \bar{x}_2^{-1}) \in L$.

**Uses and used by.** Imports `T515 LocalZetaFunction` (1 edge). Imported by `T487 GammaMultiplicativity` (1 edge) and `T540 IwahoriForms` (1).

**Results fed.** Both modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T629 `AutomorphicForms.GeneralLinear.SeparatingHeckeCharacters` (1 file, 51 lines, 13 declarations)

**What it builds.** Formulates and prepares the construction of everywhere-unramified algebraic/grossencharacter Hecke characters (`ConjugatePlaces`) over a Galois extension $K/k$ whose Frobenius values $\mu(\sigma \cdot w)$ separate distinct Galois-conjugate primes $\sigma w \neq \tau w$ up to roots of unity: $\neg\,\mathrm{IsOfFinOrder}(\mu(\sigma w) / \mu(\tau w))$ (`Hecke`, `St_hecke`). The proof raises principal-ideal generators $\beta \in K^\times$ (obtained from a power $w^h = (\beta)$) to archimedean grossencharacters `ac m t` trivial on the unit group $\mathcal{O}_K^\times$ via Dirichlet's unit theorem / Minkowski embedding (`CharacterTrivialOnUnitsInfiniteOrder`, `St_avoid`, `ExistsFormOfUnramifiedCharacter`).

**Main objects.**

- `GeneralLinearForms.Hk.gal \sigma w`, `fd k w`, `ed k w`, `Hecke \Theta`, `ac m t x` (`ConjugatePlaces:13`, `:17`, `:18`, `:23`, `:25`): the Galois action $\sigma \cdot \mathfrak{p}_w$ on finite places `Pl K`, relative inertia degree $f(w/k)$ and ramification index $e(w/k)$, the conjugate-place infinite-order character separation axiom `Hecke \Theta`, and the explicit archimedean infinity-type function $\mathrm{ac}_{m,t}(x) = \prod_{\iota : K \hookrightarrow \mathbb{C}} (\iota(x)/\overline{\iota(x)})^{m_\iota} \exp(i t_\iota \log\|\iota(x)\|)$. *Same* classical Hecke grossencharacters of trivial conductor (class-group extensions of unit-trivial infinity types `ac m t`), constructed directly without class field theory.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.SeparatingHeckeCharacters.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.Hk.{St_gal, St_avoid, CharacterTrivialOnUnitsInfiniteOrder, ExistsFormOfUnramifiedCharacter, St_hecke}` (`ConjugatePlaces:36`, `:38`, `:40`, `:45`, `:48`): establishes transitivity of $\mathrm{Gal}(K/k)$ on primes over $v$ and existence of arithmetic Frobenius of order $f(w/k)$ when inertia is trivial; proves simultaneous avoidance of torsion kernels for finitely many homomorphisms $\Gamma \to \mathbb{C}^\times$; constructs $(m, t)$ making `ac m t` trivial on $\mathcal{O}_K^\times$ and of infinite order on any non-unit-power $\beta \in K^\times$; lifts unramified grossencharacters to $\mathrm{GL}_1$ cusp forms (`ExistsFormOfUnramifiedCharacter`); and proves `Hecke satakeSystemTheory`.

**Uses and used by.** Imports `T634 IsobaricUniqueness` (1 edge). Imported by `T004 Proofs` (6 edges), `T325 Assembly` (1), `T528 ConverseTheoremPreliminaries` (1), `T635 Group01` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T631 `AutomorphicForms.GeneralLinear.SelbergClass` (2 files, 49 lines, 13 declarations)

**What it builds.** Formulates Selberg-class membership (`Statement`) and the trace-polynomial dichotomy (`TracePolynomials`) for standard and tensor-product automorphic $L$-functions: it reconciles the library's local Godement--Jacquet rational factors $(P_v, Q_v)$ and Gaussian archimedean ratios `GaussianGammaProductLeft/Right` (`St_loc`, `St_gam`) with normalized Selberg $\Gamma_{\mathbb{R}}$-products `ig \mu s = \prod_{x \in \mu} \Gamma_{\mathbb{R}}(s + x)^{-1}` ($\mathrm{Re}(x) \ge 0$) and cleared entire completions $G(s) = (s - 1)^m F(s)$ of global finite order (`ClearedFunctionalEquation`, `IsSelbergEulerProduct`, `FiniteOrderOfFiniteOrderInStrips`, `St_cls`, `St_prod`, `St_all`, `St_Sel`).

**Main objects.**

- `GeneralLinearForms.SelbergMembership.ig \mu s`, `ClearedFunctionalEquation d m G`, `IsSelbergEulerProduct d \beta F` (`SelbergClass.Statement:12`--`:15`): inverse $\Gamma_{\mathbb{R}}$-product $\prod_{x \in \mu} \Gamma_{\mathbb{R}}(s + x)^{-1}$; the cleared functional equation $N^{s/2} G(s) (-s)^m \overline{\mathrm{ig}(\mu, 1 - \bar{s})} = \varepsilon N^{(1-s)/2} \overline{G(1 - \bar{s})} (s - 1)^m \mathrm{ig}(\mu, s)$ with $N > 0$, $|\mu| = d$, $\mathrm{Re}(x) \ge 0$; and global Euler products over *all* finite places (`IsEuler \emptyset`) with $\|z\| \le 1$, nonvanishing on $\mathrm{Re}(s) \ge 1, s \neq 1$, and entire $(s - 1)^m F(s)$ of finite order in strips. *Variant* of Selberg's 1992 class $\mathcal{S}$: uses exact $\Gamma_{\mathbb{R}}(s + \mu_j)$ shifts of degree $d = [k:\mathbb{Q}] n$ (`Selberg d a F`) and allows arbitrary pole multiplicity $m \in \mathbb{N}$ at $s = 1$.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.SelbergClass.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.SelbergMembership.{St_loc, St_gam, St_one, FiniteOrderOfFiniteOrderInStrips, St_cls, St_prod, St_all, St_Sel, St_pol}` (`Statement:17`, `:19`, `:22`, `:27`, `:28`, `:29`, `:31`, `:32`; `TracePolynomials:11`): constructs the exact ramified local Euler factor $\beta_v$ ($|\beta_v| \le f.n$, every $z \in \beta_v$ a Whittaker ray `Ray v f z` so $\|z\| \le 1$ once tempered!) cancelling $P_v/Q_v$ in the local functional equation (`St_loc`); matches Gaussian archimedean Gamma ratios with $\mathrm{ig}(\mu, s)$ having $\mathrm{Re}(\mu_j) \ge 0$ (`St_gam`); upgrades strip-finite-order entire functions with functional equation to global finite order $\rho$ via Phragm\'en--Lindel\"of (`FiniteOrderOfFiniteOrderInStrips`); and concludes `SelbergClassOfLiftsAndProducts` (`St_Sel`, feeding `Results.grandRiemann`) and `TracePolynomialDichotomy` (`St_pol`, feeding `Results.words`).

**Uses and used by.** Imports `T510 Background` (2 edges), `T642 StandardFunctionalEquation` (1), `T677 LiftsWithoutProducts` (1), `T573 TemperedEverywhere` (1). Imported by `T004 Proofs` (11 edges), `T609 GammaPoleCount` (1), `T360 EveryPlace` (1).

**Results fed.** Both modules lie in the import closure of 16+ `Results.*` theorems (feeding `Results.words` and `Results.riemann_hypothesis_automorphic_and_sato_tate` / `grandRiemann` via `T360` and `T325`).

---

### T632 `AutomorphicForms.GeneralLinear.TwistsAndSmoothing` (2 files, 49 lines, 8 declarations)

**What it builds.** Formulates fundamental adelic analysis helpers (`BoxMeans`, `ModerateGrowth`): evaluating the adelic periodic average `avg F` of an $L\widehat{\mathcal{O}}_k$-invariant periodic function $F : (\mathbb{A}_k)^\iota \to \mathbb{C}$ as a real Euclidean cube integral $[0, L]^{\iota \times [k:\mathbb{Q}]}$ along a $\mathbb{Z}$-basis of $\mathcal{O}_k$ (`RealBoxMeanFormula`), deducing global $\mathrm{GL}_n(\mathbb{A}_k)$-continuity from archimedean continuity on finite-level functions (`St_cont`), constructing integer-level ideles (`IntegerLevelIdeleExists`), checking stability of cusp forms and moderate growth under real determinant twists $e^{-x \log|\det g|}$ (`DetTwistPreservesCuspForms`), and producing unipotent finite-difference smoothing estimates (`SmoothingByConvolution`).

**Main objects.**

- `GeneralLinearForms.TwistsAndSmoothing.pt t`, `ht0 y`, `Mod \varphi` (`BoxMeans:11`; `ModerateGrowth:13`, `:14`): real-span embedding $t \mapsto \sum_j t_j b_j \in \mathbb{R} \otimes_{\mathbb{Q}} k$ of the chosen $\mathbb{Z}$-basis of $\mathcal{O}_k$, archimedean matrix height $\|y\| + \|y^{-1}\|$, and archimedean moderate growth $\|\varphi(j_E(y)g)\| \le C\,\mathrm{ht}_0(y)^N$. *Same* classical adelic fundamental-domain box integration and Harish-Chandra moderate growth.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.TwistsAndSmoothing.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.TwistsAndSmoothing.{RealBoxMeanFormula, St_cont, DetTwistPreservesCuspForms, SmoothingByConvolution}` (`BoxMeans:13`, `:17`; `ModerateGrowth:16`, `:20`): equates $\int_{[0,L]^{\iota \times d}} F(\iota_\infty(\mathrm{pt}(t)))\,dt = L^{|\iota|\,[k:\mathbb{Q}]}\,\mathrm{avg}(F)$ for $L\widehat{\mathcal{O}}_k$-invariant periodic $F$; proves that multiplying $\varphi$ by $e^{-x \log|\det g|}$ shifts Satake parameters by $q_v^x$ while preserving cuspidality, level, and moderate growth; and constructs a convolution-smoothed eigenform $\psi \neq 0$ in the same Hecke-level space satisfying $N$-th order unipotent finite-difference bounds $\|\sum_{j=0}^N (-1)^j \binom{N}{j} \psi(g\, j_E(c^j))\| \le C B \|c - 1\|^N$ for $(c - 1)^2 = 0$.

**Uses and used by.** Imports `T667 CharacterExtension` (1 edge). Imported by `T004 Proofs` (8 edges) and `T505 GodementJacquet` (2).

**Results fed.** Both modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T634 `AutomorphicForms.GeneralLinear.IsobaricUniqueness` (2 files, 48 lines, 7 declarations)

**What it builds.** Formulates the idele-valuation homomorphism `ord : Pl k \to (Ad k)^\times \to \mathbb{Z}` (`IdeleOrders`) and strong multiplicity one for real-shifted isobaric sums $\boxplus_i \pi_i \otimes |\det|^{x_i}$ inside an abstract `CuspFormTheory` $\Theta$ (`IsobaricSums`: `St_uniq`), together with existence of unramified split/conjugate primes in quadratic extensions (`St_split`, `St_law`).

**Main objects.**

- `GeneralLinearForms.IsobaricUniqueness.IsSum \Theta S m`, `ev m v`, `AreConjugatePlaces₃ k w w'` (`IsobaricSums:13`, `:14`, `:16`): finite multisets $m$ of pairs $(x_i, \pi_i) \in \mathbb{R} \times \mathrm{Sys}(k)$ with each $\pi_i$ cuspidal off $S$ in $\Theta$; their evaluated isobaric Satake multiset $\bigsqcup_{(x, \pi) \in m} q_v^x \cdot \pi(v)$; and distinct primes $w \neq w'$ of $k'$ lying over the same prime of $k$. *Same* classical Jacquet--Shalika isobaric strong multiplicity one theorem (`St_uniq`), stated abstractly for any `CuspFormTheory \Theta` satisfying `Θ.Ok`.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.IsobaricUniqueness.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.IsobaricUniqueness.{St_ord, St_uniq, St_split, St_law}` (`IdeleOrders:10`; `IsobaricSums:20`, `:22`, `:25`): constructs the continuous locally-constant valuation map $\mathrm{ord}_v : (\mathbb{A}_k)^\times \to \mathbb{Z}$ matching ideal multiplicities on $k^\times$ and Kronecker $\delta_{w,v}$ on embedded uniformizers; proves that under `Θ.Ok`, cofinite equality $\mathrm{ev}(m, v) = \mathrm{ev}(m', v)$ of shifted isobaric sums forces exact multiset equality $m = m'$ (`St_uniq`, by peeling off the top real shift $x_{\max}$ via Rankin--Selberg poles in `T636 PairGroupings.St_pole`!); and deduces from `QuadLaw k' \kappa S` that infinitely many primes split into distinct conjugate pairs $(w, w')$ outside $S'$.

**Uses and used by.** Imports `T598 EulerProductPoles` (1 edge) and `T666 TwistsAndConjugates` (1). Imported by `T004 Proofs` (12 edges), `T519 InducedSystems` (1), `T637 SatakeSystems` (1), `T629 SeparatingHeckeCharacters` (1), `T528 ConverseTheoremPreliminaries` (1).

**Results fed.** Both modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T635 `AutomorphicForms.GeneralLinear.Group01` (1 file, 47 lines, 15 declarations)

**What it builds.** Proves quadratic reciprocity and $\mathrm{GL}_1$-automorphy of quadratic Legendre characters $\mathrm{leg}(\alpha)$ and cyclotomic Dirichlet-norm characters $\chi \circ N_{k/\mathbb{Q}}$ over an arbitrary number field $k$ *without* invoking class field theory (`Part01`): following Weil's adelic quadratic-form / Hecke-theta method, it defines the finite-adele quadratic Gauss integral `Gf a L = \int_{L\widehat{\mathcal{O}}_k \times B_\infty(1)} \psi(a_{\mathrm{fin}} x^2)\, d\mu_{\mathbb{A}}`, proves its local factorization and Legendre-symbol transformation (`St_g1`, `St_g2`, `St_g3`), combines archimedean theta-lattice scaling (`RiemannGroup01Def2`) with global adelic Poisson summation on $x \mapsto \psi(a x^2)$ (`St_g4`, `St_g5`) to prove product-one on totally positive local squares `One S M \xi`, and concludes `satakeSystemTheory.Cusp S (ch (leg \alpha))` (`St_leg`) and `satakeSystemTheory.Cusp S (ch (\chi \circ N))` (`St_dir`).

**Main objects.**

- `GeneralLinearForms.Rq.ordv v x`, `One S M \xi`, `Big D a L`, `Gf a L` (`Group01.Part01:14`--`:18`): additive valuation $-\log(v(x)) \in \mathbb{Z}$; elements $\xi \in k^\times$ that are squares in $\mathbb{R} \otimes_{\mathbb{Q}} k$ (i.e.\ totally positive at all real places) and $\equiv 1 \pmod{M_v}$ for $v \in S$; level sufficiency $\|D_v\|_v \le \|4 a_v L_v^2\|_v$; and the truncated adelic Gauss integral $\mathrm{Gf}(a, L)$. *Same* classical Weil 1964 adelic quadratic-reciprocity Gauss-sum functional, stripped to 47 lines of elementary Haar integration.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.Group01.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.Rq.{Group01Def1, St_g3, St_g4, St_g5, St_leg, St_dir, St_sig}` (`Part01:22`, `:30`, `:36`, `:38`, `:40`, `:41`, `:43`): proves that any unit-norm place function $e : \mathrm{Pl}(k) \to \mathbb{C}$ trivial on `One S M \xi` arises from an idele class character (`Group01Def1`); evaluates $\mathrm{Gf}(b, L) = \big(\prod_{v \notin S} \mathrm{leg}_v(\alpha)^{\mathrm{ord}_v(a D^{-1})}\big) \mathrm{Gf}(a, L)$ when $b_v = \alpha a_v$ off $S$ (`St_g3`); uses adelic quadratic Poisson summation (`St_g4`) to show $\mathrm{Gf}(\mathrm{ru}(a\xi), L) = r\,\mathrm{Gf}(\mathrm{ru}(a), L)$ with $r > 0$ when $\xi$ is an archimedean square (`St_g5`), forcing the Legendre product on `One S M \xi` to equal $1$ and yielding `St_leg`, `St_dir`, and Galois-conjugate invariance `St_sig`.

**Uses and used by.** Imports `T667 CharacterExtension` (1 edge) and `T629 SeparatingHeckeCharacters` (1). Imported by `T004 Proofs` (8 edges), `T519 InducedSystems` (2), `T505 GodementJacquet` (1), `T592 JacquetShalikaBound` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T636 `AutomorphicForms.GeneralLinear.PairGroupings` (1 file, 47 lines, 13 declarations)

**What it builds.** Formulates the Rankin--Selberg pair-continuation and pole-matching calculus inside an abstract `CuspFormTheory` $\Theta$ (`Statement`): multiset tensor algebra (`MultisetTensorRulesAllFields`), nonvanishing on $\mathrm{Re}(s) \ge 1$ of completed pair $L$-functions (`IsZeroFreePairContinuation`, `CuspidalPairFactorData`), cross-cancellation of poles between two shifted pair-multisets $m, m'$ having equal cofinite Euler factors (`St_grp`, `St_pole`), the Jacquet--Shalika shift bound $x_i < 1$ and existence of a non-negative maximal shift $x_{\max} \ge 0$ in any cuspidal decomposition of $a \otimes b$ (`St_sh`), and logarithmic-derivative Dirichlet-series bounds (`CuspidalCoefficientSeries`, `St_ser`).

**Main objects.**

- `GeneralLinearForms.PairGroupings.IsZeroFreePairContinuation S a b H u m`, `Tm \Theta S a b m`, `tot m`, `Two \Theta S m m'`, `cf S a b` (`PairGroupings.Statement:13`--`:18`): analytic continuation $H(s)$ of $(s - 1 - iu)^m L^S(s, a \times b)$ nonvanishing on $\mathrm{Re}(s) \ge 1$ with exact pole multiplicity $m \in \{0, 1\}$ at $1 + iu$; decomposition `Tm` of $a \otimes b$ off $S$ into shifted cuspidal systems $\boxplus_{(x, c) \in m} q_v^x c$; formal sum of shifted tensor pairs `tot m`; equality off $S$ of two such formal pair-sums (`Two`); and the log-derivative prime-power coefficient `cf S a b p = lw S (\mathrm{ps}_1(a)\,\mathrm{ps}_1(b)) p`. *Same* classical Jacquet--Shalika Euler-product pole-cancellation algebra, abstracted to `CuspFormTheory`.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.PairGroupings.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.PairGroupings.{CuspidalPairFactorData, St_grp, St_pole, St_sh, CuspidalCoefficientSeries, St_ser}` (`Statement:32`, `:33`, `:37`, `:39`, `:41`, `:43`): under `Θ.Ok`, constructs a zero-free continuation on $\mathrm{Re}(s) \ge 1$ for every cuspidal pair $(a, b)$; proves that if $\mathrm{tot}(m) = \mathrm{tot}(m')$ off $S$ and $m$ attains its maximum real shift $Y$ on a self-dual pair $(c, \bar{c})$ while $m'$ has all shifts $< 1 + Y$, then $m'$ must also contain a self-dual pair $(c', \bar{c}')$ at shift $Y$ (`St_pole`, because no factor $H(s - x')$ can vanish at $s = 1 + Y + iu$ to cancel the $s = 1 + Y$ pole!); bounds all isobaric product shifts strictly below $1$ (`St_sh`); and proves $\|-\frac{H'}{H}(s) + \frac{m}{s - 1 - iu}\| \le \frac{1}{\mathrm{Re}(s) - 1} + C$ for $\mathrm{Re}(s) > 1$.

**Uses and used by.** Imports `T691 LogarithmicDerivatives` (1 edge) and `T637 SatakeSystems` (1). Imported by `T004 Proofs` (8 edges) and `T650 StandardLFunctions` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T637 `AutomorphicForms.GeneralLinear.SatakeSystems` (3 files, 47 lines, 4 declarations)

**What it builds.** Instantiates the abstract `CuspFormTheory` interface (`T510`, `T598`, `T636`) on concrete $\mathrm{GL}_n$ cuspidal automorphic Satake systems `satakeSystemTheory` (`AnalyticProperties`, `ProductsAndLifts`, `SatakeHeights`): verifies `satakeSystemTheory.Ok`, `GrowthBounds`, quadratic-extension compatibility `G5`, and `Deep k` under `RiemannHypothesisCuspForms k` (`SatakeSystemAnalyticProperties`); transfers `WeakBaseChange` and `ProductsExactOff` to `satakeSystemTheory` (`WeakLiftsOfSatakeSystems`, `ProductsAndWeakLiftsTransfer`); and states place-independence of Satake exponent heights (`St_Hts := SatakeExponentsPlaceIndependent`).

**Main objects.**

- `GeneralLinearForms.SatakeSystems.{SatakeSystemAnalyticProperties, WeakLiftsOfSatakeSystems, ProductsAndWeakLiftsTransfer, St_Hts}` (`AnalyticProperties:11`; `ProductsAndLifts:12`, `:13`; `SatakeHeights:12`): the four bridge propositions certifying that `satakeSystemTheory` satisfies every analytic, tensor-product, and 3-step quadratic-tower (`Tower8 F`) hypothesis of the abstract Euler-product/Dirichlet-mean engine. *New* architectural bridge decoupling pure $L$-series / Satake-parameter arguments from adelic $\mathrm{GL}_n$ integral representations.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 4 `Prop` signatures are proved in `T004 Proofs.SatakeSystems.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.SatakeSystems.{SatakeSystemAnalyticProperties, ProductsAndWeakLiftsTransfer, St_Hts}` (`AnalyticProperties:11`; `ProductsAndLifts:13`; `SatakeHeights:12`): discharges `satakeSystemTheory.Ok`, `LiftingHypotheses₂ satakeSystemTheory F` under 3-step quadratic weak base change, and `SatakeExponentsPlaceIndependent`.

**Uses and used by.** Imports `T510 Background` (4 edges), `T634 IsobaricUniqueness` (1), `T608 PrimeOrderCharacters` (1). Imported by `T004 Proofs` (7 edges), `T636 PairGroupings` (1), `T678 PrimePowerSums` (1), `T662 SatakeUniqueness` (1), `T494 ArchimedeanConverse` (1), `T507 EigenvectorFromZeros` (1), `T540 IwahoriForms` (1), `T665 NormTwist` (1).

**Results fed.** All 3 modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T638 `AutomorphicForms.GeneralLinear.ComplexPlaces` (2 files, 46 lines, 9 declarations)

**What it builds.** Formulates two complementary ingredients for complex places and arbitrary number-field extensions (`InfinitesimalCharacters`, `SeparatingRootCounts`): (1) matching holomorphic and antiholomorphic $\mathrm{GL}_n(\mathbb{C})$ infinitesimal characters along conjugate embeddings $w, \bar{w} : K \hookrightarrow \mathbb{C}$ of a totally complex field with the archimedean parameter lists `(rA \mathbb{C}, rB \mathbb{C})` (`InfinitesimalCharacterAlongConj`, `TotallyComplexInfinitesimalChars`, `EigenformInfinitesimalCharsOfLists`), and (2) an algebraic root-multiplicity separation engine (`SignedRootCountBalance`, `TwistsSeparatePlaces`, `UnramifiedCharactersIndependent`) that disentangles local $f_u$-th power polynomial Euler-factor identities $\sum_u C_u(z^{f_u} / c_u^k) = 0$ across places $u \in V$ lying over a base prime $v$ by twisting with powers $N \in \mathbb{N}$ of an independent unramified Hecke character $\kappa$ (`Fre V fd \kappa`).

**Main objects.**

- `GeneralLinearForms.ComplexPlaces.ArU A'`, `cjG n`, `Fre V fd c` (`InfinitesimalCharacters:11`, `:13`; `SeparatingRootCounts:13`): compatibility of a `UniformInfinitePlaces K \mathbb{C}` structure with `infinitePlaceEmbedding w e`; entrywise complex conjugation on $\mathrm{GL}_n(\mathbb{C})$; and pairwise torsion-freeness $\neg\,\mathrm{IsOfFinOrder}(c(u)^{f(u')} / c(u')^{f(u)})$ for distinct $u \neq u' \in V$. *New* elementary root-counting separation lemma (`SignedRootCountBalance` + `TwistsSeparatePlaces`) isolating individual primes $w \mid v$ inside base-change and automorphic-induction local functional equations.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.ComplexPlaces.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ComplexPlaces.{TotallyComplexInfinitesimalChars, EigenformInfinitesimalCharsOfLists, SignedRootCountBalance, TwistsSeparatePlaces, UnramifiedCharactersIndependent}` (`InfinitesimalCharacters:16`, `:18`; `SeparatingRootCounts:15`, `:18`, `:21`): identifies `HasInfinitesimalCharacter` at $w$ and $\bar{w}$ with holomorphic `InfAt` (`rA \mathbb{C}`) and antiholomorphic `HasAntiholomorphicInfinitesimalCharacter` (`rB \mathbb{C}`); proves that a signed root-multiplicity balance $\sum_i (\mathrm{mult}_{z^{f_i}}(A_i) - \mathrm{mult}_{z^{f_i}/Q^{f_i}}(A_i) - \mathrm{mult}_{z^{f_i}}(P_i)) = \sum_j (\mathrm{mult}_{z^{f'_j}}(A'_j) - \mathrm{mult}_{z^{f'_j}/Q^{f'_j}}(A'_j))$ with $Q > 1$ forces $P_i = \emptyset$ and exact equality of root counts; and constructs unramified $\mathrm{GL}_1$ forms realising $\kappa^N$ for all $N \in \mathbb{N}$ with `Fre V fd \kappa`.

**Uses and used by.** Imports `T509 ArchimedeanParameters` (3 edges), `T494 ArchimedeanConverse` (1), `T618 SphericalZetaIntegral` (1), `T487 GammaMultiplicativity` (1). Imported by `T004 Proofs` (7 edges), `T020 NumberFields` (1), `T557 ProductsFromTransfers` (1), `T681 RationalPlaces` (1), `T563 SphericalVectors` (1), `T682 TemperedProducts` (1), `T521 EisensteinSums` (1), `T550 RecurrencesAndSeparation` (1), `T583 WeakTransferTowers` (1).

**Results fed.** Both modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T639 `AutomorphicForms.GeneralLinear.TemperedCorollaries` (3 files, 46 lines, 5 declarations)

**What it builds.** Collects the top-level analytic corollaries of global temperedness (`ClassicalMaassForms`, `RiemannHypothesisForPairs`, `TotallyRealFields`): Selberg's eigenvalue $1/4$ / classical Maass-form temperedness statement (`ClassicalMaassFormsStatement := ClU`), the deduction of the Riemann hypothesis for Rankin--Selberg pair $L$-functions $L(s, \pi \times \pi')$ from standard cuspidal RH, unramified Ramanujan $\|z\| = 1$, and exact products (`RiemannHypothesisForPairs`), the strict Selberg-type bound $|\mathrm{Re}(z)| < 1/2$ (upgraded to $\mathrm{Re}(z) = 0$ in `T672`) on unitary-fixed spherical complex parameters (`SphericalComplexParameterBound`), `St_Cor := LastCor`, and `TotallyRealTemperednessStatement := LastEvT`.

**Main objects.**

- `GeneralLinearForms.TemperedCorollaries.{ClassicalMaassFormsStatement, RiemannHypothesisForPairs, SphericalComplexParameterBound, St_Cor, TotallyRealTemperednessStatement}` (`ClassicalMaassForms:12`; `RiemannHypothesisForPairs:11`--`:13`; `TotallyRealFields:12`): the five capstone corollary propositions connecting `T573 TemperedEverywhere`, `T616 ExactTransfers`, and `T619 BoundedCoefficients` to `T360 EveryPlace` and `T325 Assembly`. *Same* classical Rankin--Selberg RH, Ramanujan--Petersson, and Selberg $1/4$ statements.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 5 `Prop` signatures are proved in `T004 Proofs.TemperedCorollaries.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.TemperedCorollaries.{RiemannHypothesisForPairs, ClassicalMaassFormsStatement, TotallyRealTemperednessStatement}` (`RiemannHypothesisForPairs:11`; `ClassicalMaassForms:12`; `TotallyRealFields:12`): reduces pair RH (`RiemannHypothesisForPairs₂ k`) to single-form cuspidal RH via exact tensor-product isobaric decomposition, and packages `ClU`, `LastCor`, and `LastEvT`.

**Uses and used by.** Imports `T510 Background` (3 edges), `T616 ExactTransfers` (3), `T619 BoundedCoefficients` (2). Imported by `T004 Proofs` (6 edges) and `T360 EveryPlace` (3).

**Results fed.** All 3 modules lie in the import closure of 16+ `Results.*` theorems (directly feeding `ramanujan_selberg`, `eigenvalue_one_quarter_implies_artin`, and `riemann_hypothesis_automorphic_and_sato_tate`).

---

### T640 `AutomorphicForms.GeneralLinear.NumberFieldPlaces` (1 file, 45 lines, 13 declarations)

**What it builds.** Formulates foundational algebraic-number-theory lemmas on finite places `Pl k` of a number field (`Statement`): norm lower bounds $q_v \ge 2$, infinitude of `Pl k`, and rigidity $q_v^{-iu} = 1\ (\forall v \notin S) \implies u = 0$ (`St_q1`, `638` cross-file refs!); convergence of $\sum_v q_v^{-s}$ for $s > 1$ (`St_q2`); finiteness and product-norm bound $\prod_{v \ni \alpha} q_v \le N(\alpha)$ for prime divisors of $\alpha \neq 0$ (`St_q3`); lifting of finite places and norm power law $q_w = q_v^{f(w/v)}$ (`St_up`); finiteness of ramification (`St_unr`); quadratic Frobenius splitting criteria and Euler's criterion for the quadratic symbol `leg` (`QuadraticSplittingByFrobenius`, `St_leg`, `St_frobSq`, `St_sqrt`); CM / uniform-conjugation inheritance (`ComplexConjugationRules`); and preservation of total reality along infinity-unramified extensions (`St_real`).

**Main objects.**

- `GeneralLinearForms.NumberFieldPlaces.avg J g` (`NumberFieldPlaces.Statement:42`): finite multiset average $|J|^{-1} \sum_{x \in J} g(x) \in \mathbb{C}$, alongside the 12 algebraic number-field place `Prop` bundles (`St_q1`..`St_real`). *Same* classical Dedekind-domain prime-ideal, Frobenius, quadratic-residue, and CM-field facts over Mathlib's `NumberField` / `RingOfIntegers` (`\mathcal{O} k`).

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.NumberFieldPlaces.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.NumberFieldPlaces.{St_q1, St_q3, St_up, ComplexConjugationRules, St_leg, St_sqrt, St_real}` (`Statement:10`, `:13`, `:15`, `:25`, `:28`, `:36`, `:40`): proves $q_v \ge 2$, infinitude of primes, $q_v^{-iu} = 1$ rigidity, $\prod_{v \mid (\alpha)} q_v \le |N_{k/\mathbb{Q}}(\alpha)|$, $q_w = q_v^{f(w/v)}$, multiplicativity and character-orthogonality $\sum_{x \in \mathcal{O}_k/\mathfrak{p}_v} \mathrm{leg}_v(x) = 0$ at odd primes, `QuadLaw k' (leg d) T` for $k' = k(\sqrt{d})$, and CM/totally-real extension rules.

**Uses and used by.** Imports `T510 Background` (1 edge). Imported by `T004 Proofs` (26 edges), `T598 EulerProductPoles` (1), `T679 SaturatedPlaceSets` (1), `T666 TwistsAndConjugates` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T641 `AutomorphicForms.GeneralLinear.PrimePowerMeans` (2 files, 43 lines, 8 declarations)

**What it builds.** Specializes the ultrafilter Dirichlet mean `T610 DirichletAnalysis.mean` to prime-power pairs `p = (v, r) : PlaceExponentPair F` weighted by the von Mangoldt log-norm `lw S (fun _ => 1) p` (`Means`), and states $\mathbb{C}$-linearity of spherical Hecke operators (`HeckeLinearity`). Crucially, it proves that convergent prime-power series, finite-set modifications under $O(Q(p)^t)$ ($t < 1$) bounds, and all *higher* prime powers $r \ge 2$ of bounded sequences (`HigherPrimePowersMeanZero`) have `M1`-mean equal to $0$!

**Main objects.**

- `GeneralLinearForms.PrimePowerMeans.M1 S g` (`PrimePowerMeans.Means:13`): the log-norm weighted ultrafilter mean $\mathrm{mean}_{Q_p}\big(p \mapsto \|\mathrm{lw}_S(1)(p)\|_+ \cdot g(p)\big)$ over `PlaceExponentPair F` ($Q_p(v, r) = q_v^r$). *Variant* of classical prime-number-theorem / Selberg orthogonality inner products: because `M1 S` uses `T610`'s ultrafilter limit at $s = 1 + \frac{1}{n+1}$, `HigherPrimePowersMeanZero` discards $r \ge 2$ prime powers under a mild uniform bound $g(v, r) \le A$ (`g (v, 1) = 0 \implies M1 S g = 0`) and `PrimePowerMeanFinitePlacesInvariance` shows `M1 S g = M1 T g` even under a sub-trivial bound $g(p) \le A Q_p(p)^t$ with *any* $t < 1$!

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.PrimePowerMeans.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.PrimePowerMeans.{PrimePowerMeanLinearCombination, PrimePowerMeanFinitePlacesInvariance, HigherPrimePowersMeanZero, PlaceNormIsPrimePower, HeckeOperatorLinearity}` (`Means:16`, `:23`, `:25`, `:26`; `HeckeLinearity:10`): establishes $\mathbb{R}_{\ge 0}$-linearity, monotonicity, and residue matching (`HasSimplePoleOnLogDerivSeries [1, \infty) S g r \implies M1 S g = r`) of `M1 S`; invariance under enlarging $S \subseteq T$ when $g(p) \le A Q_p(p)^t$ ($t < 1$); vanishing on higher prime powers $r \ge 2$ when $g(p) \le A$; $N(\mathfrak{p}_v) = p^f$ with $1 \le f \le [F:\mathbb{Q}]$; and $\mathbb{C}$-linearity of `hecke v (blockScalarDiagonal i \varpi)`.

**Uses and used by.** Imports `T510 Background` (2 edges) and `T598 EulerProductPoles` (1). Imported by `T004 Proofs` (9 edges), `T642 StandardFunctionalEquation` (2), `T521 EisensteinSums` (1), `T678 PrimePowerSums` (1).

**Results fed.** Both modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T642 `AutomorphicForms.GeneralLinear.StandardFunctionalEquation` (1 file, 43 lines, 9 declarations)

**What it builds.** Formulates the global Godement--Jacquet standard $L$-function functional equation at *arbitrary* ramified level over a totally real number field $k$ (`Statement`): it chooses a closed invariant level-$M$ subspace $\mathcal{U}$ containing a simultaneous `IsSimpleVector u M \varphi` at every bad place $u \in S$ (`ExistsClosedSpaceOfFormsOfLevel`), evaluates the primal and dual global matrix-zeta integrals (`ZetaIntegralEvaluationAnyLevel`, `DualZetaIntegralEvaluationAnyLevel`), applies matrix Poisson summation (`PoissonSummationAnyLevel`) with compactly supported Fourier-vanishing-on-singular-matrices archimedean Schwartz test functions $\Psi_i \in \mathcal{S}(M_n(\mathbb{R}))$, and cancels the local rational factors $P_u(q_u^{-s}) / Q_u(q_u^{-s})$ ($u \in S$) against the Gaussian archimedean Gamma factors (`StandardFunctionalEquationAnyLevel`, `St_gam`, `St_rec`).

**Main objects.**

- `GeneralLinearForms.FunctionalEquationLevel.pe S P s`, `StandardFunctionalEquationIdentity H u m P Q E E' c b` (`StandardFunctionalEquation.Statement:29`, `:34`): the finite-set rational polynomial prefactor $\prod_{u \in S} P_u(q_u^{-s})$, and the cleared global functional equation $P(s) H(s) E'(s) (iu - s)^m = c\, e^{b(1-s)} Q(s) \overline{H(1 - \bar{s})} E(s) (s - 1 - iu)^m$. *Variant* of classical Godement--Jacquet (1972): rather than computing exact ramified local $\varepsilon(s, \pi_u, \psi_u)$ and $L(s, \pi_u)$ first, it retains the coprime rational polynomials $P_u(q_u^{-s}), Q_u(q_u^{-s})$ from `HasScalarZetaCoefficients` and an exponential conductor bound $|b| \le B \cdot f.n$, and then extracts the true local Euler factor $\det(I - X\,\mathrm{diag}(\beta_u))$ *a posteriori* in `T631 SelbergClass.St_loc`!

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.StandardFunctionalEquation.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.FunctionalEquationLevel.{ExistsClosedSpaceOfFormsOfLevel, PoissonSummationAnyLevel, StandardFunctionalEquationAnyLevel, St_gam, St_rec}` (`Statement:21`, `:30`, `:35`, `:38`, `:40`): proves global strip-finite order `IsEntireFiniteOrderInStrips H` and `StandardFunctionalEquationIdentity` with $|b| \le B \cdot f.n$ for any cusp form $f$ over a totally real field $k$; establishes the critical-line archimedean norm ratio $\|\prod_i G_R(L_i, s)\| = \kappa e^{\beta\,\mathrm{Im}(s)} \|\prod_i G_L(L_i, s)\|$ on $\mathrm{Re}(s) = 1/2$ (`St_gam`); and states the shift-$2$ archimedean Gamma recurrence (`St_rec`).

**Uses and used by.** Imports `T641 PrimePowerMeans` (2 edges), `T509 ArchimedeanParameters` (2), `T650 StandardLFunctions` (1), `T521 EisensteinSums` (1), `T510 Background` (1), `T679 SaturatedPlaceSets` (1), `T540 IwahoriForms` (1), `T665 NormTwist` (1), `T515 LocalZetaFunction` (1), `T618 SphericalZetaIntegral` (1). Imported by `T004 Proofs` (10 edges), `T621 LocalLevelBound` (1), `T631 SelbergClass` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T644 `AutomorphicForms.GeneralLinear.FieldClassBasics` (2 files, 40 lines, 5 declarations)

**What it builds.** Directly proves (`5` `theorem` declarations in-topic, `0` `def`s!) five foundational bridge lemmas (`Basic`, `CommonLevelPlaces`) connecting rational-integer-saturated place sets `FieldClass.LevelPlaces` and solvable-tower transfer classes `FieldClass.Reach` between `T510 Background` and `T004 Proofs`. In particular, it proves that every finite set of places $S \subset \mathrm{Pl}(F)$ is contained in a saturated `FieldClass.LevelPlaces` set $S'$ cut out by the single rational integer $N = |6\,\mathrm{disc}(F)| \prod_{v \in S} N(\mathfrak{p}_v) \neq 0$, and deduces existence of a common `LevelPlaces` bad set $S'$ simultaneously uniformizing any finite family of eigenforms $\{g_i\}_{i \in \iota}$ (`s0T`).

**Main objects.**

- No new types or `def` declarations (`0` `def`/`structure`); operates directly on `FieldClass.{LevelPlaces, LiftsAndProducts, Reach, ReachOfTransfers}` and `FieldsBelow.{IsSolubleClosedTransferClass, LastEv, LastWide}` from `T510 Background` and `T004 Proofs`.

**Main theorems.** *(All 5 declarations in this topic are proved `theorem`s in-topic!)*

- `GeneralLinearForms.FieldClassBasics.exists_superset_levelPlaces` (`Basic:7`): for any number field $F$ and $S : \mathrm{Finset}(\mathrm{Pl}\,F)$, setting $N := |6\,\mathrm{disc}(F)| \prod_{v \in S} N(\mathfrak{p}_v) \neq 0$ produces a finite place set $S' = \{v : (N : \mathcal{O}_F) \in \mathfrak{p}_v\} \supseteq S$ satisfying `FieldClass.LevelPlaces S'`.
- `GeneralLinearForms.FieldClassBasics.{fieldClass_liftsAndProducts_of_liftsAndProducts, reach_tower_holds, fieldClass_condition_of_fieldsBelow}` (`Basic:21`--`:23`): projects `LiftsAndProducts` to `FieldClass.LiftsAndProducts`, verifies `IsSolubleClosedTransferClass FieldClass.Reach`, and combines `LastEv` and `LastWide` into `FieldClass.ReachOfTransfers`.
- `GeneralLinearForms.FieldClassBasics.s0T` (`CommonLevelPlaces:7`): given `NumberFieldPlaces.St_q3`, any finite family $g : \iota \to \mathrm{Form}(k)$ of eigenforms and finite set $B \subset \mathrm{Pl}(k)$ admits a saturated superset $S \supseteq B$ with `FieldClass.LevelPlaces S` and Satake parameter systems `Par (g i) S a_i` for every $i \in \iota$.

**Uses and used by.** Imports `T510 Background` (1 edge) and `T004 Proofs` (1). Imported by `T004 Proofs` (1 edge, inside `Proofs.FieldFamilies`).

**Results fed.** Although consumed inside `T004 Proofs` outside the direct syntactic import closure of `Results`'s named declaration modules, `REACH2` shows all `5/5` theorems in `T644` lie in the declaration dependency graph of **23 of 24** traceable `Results.*` theorems!

---

### T645 `AutomorphicForms.GeneralLinear.FieldFamilies` (2 files, 39 lines, 11 declarations)

**What it builds.** Formulates the number-field-class descent and ascent hierarchy (`TotallyRealAndCM`, `TowerLiftsInductions`) that propagates automorphic lifts, products, and inductions from $\mathbb{Q}$ and totally real fields to CM fields, solvable towers over totally real fields, and arbitrary number fields via Brauer--solvable Galois overfields: characterizing uniform complex conjugation as totally real or CM (`ConjugationIffTotallyRealOrCM`), constructing a common Galois-over-$\mathbb{Q}$ composite preserving total reality and uniform conjugation (`CommonGaloisOverfield`), ascending `FieldClass.Reach` and `StF k K` along solvable Galois extensions (`LiftsInductionsSolubleGalois`), and concluding `FieldFamiliesOfTransfers` (`FieldFamiliesHold`) and `SolubleTowerConsequences` (`St_QAll`).

**Main objects.**

- `GeneralLinearForms.FieldFamilies.{ConjugationIffTotallyRealOrCM, CommonGaloisOverfield, ReachIffSolubleTowerOverTotallyReal, FieldFamiliesHold, LiftsInductionsSolubleGalois, St_QAll}` (`TotallyRealAndCM:9`--`:13`; `TowerLiftsInductions:14`--`:20`): proposition bundles governing closure of `FieldClass.Reach` under solvable towers `Abv TotallyRealFields K` and Galois overfields $L/\mathbb{Q}$. *Same* classical Arthur--Clozel / Harris--Taylor solvable-base-change field hierarchy (totally real $\subset$ CM $\subset$ solvable over totally real $\subset$ general number fields via Galois closure + Brauer induction).

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 11 `Prop` signatures are proved in `T004 Proofs.FieldFamilies.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.FieldFamilies.{ConjugationIffTotallyRealOrCM, CommonGaloisOverfield, ReachIffSolubleTowerOverTotallyReal, LiftsInductionsSolubleGalois, St_abv, St_QAll}` (`TotallyRealAndCM:9`, `:10`, `:12`; `TowerLiftsInductions:18`--`:20`): proves `HasUniformConjugation k \leftrightarrow TotallyRealOrCM k`; embeds any two totally real (resp.\ CM) fields into a common Galois extension $L/\mathbb{Q}$ that remains totally real (resp.\ has uniform conjugation); identifies `Reach K` with `Abv TotallyRealFields K` (fields lying below a solvable tower over a totally real field); and ascends `FieldClass.Reach` and `StF` along solvable Galois extensions to yield `SolubleTowerConsequences`.

**Uses and used by.** Imports `T668 PlacesAndEmbeddings` (1 edge), `T510 Background` (1), `T494 ArchimedeanConverse` (1), `T557 ProductsFromTransfers` (1), `T540 IwahoriForms` (1), `T521 EisensteinSums` (1). Imported by `T004 Proofs` (12 edges) and referenced in `T360 EveryPlace` (11 declaration refs).

**Results fed.** Consumed via `T004 Proofs` and `T360 EveryPlace.Assembly` on the global field-family bootstrap route feeding the `Results.*` theorems over general number fields.

---

### T647 `AutomorphicForms.GeneralLinear.ArchimedeanBounds` (1 file, 38 lines, 11 declarations)

**What it builds.** Formulates the local archimedean Capelli--Laplace iterative exponent-improvement machine (`Statement`) on $\mathrm{GL}_{m+1}(\mathbb{K})$ ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$): bi-invariant Haar measures and symmetric $C^\infty_c$ approximations to the identity (`HaarMeasureAndTestFunctionsExist`), Sobolev smoothing by convolution (`St_der`), equivalence between distributional (`WkI`, `WAt`) and classical (`InfAt`) infinitesimal characters (`WeakInfinitesimalCharacterTranslates`), adjoint convolution kernels for Capelli operators `caps u` (`TestFunctionConvolutionTransfer`, `CapelliOperatorSmoothEquivariant`), restriction of the shifted Capelli operator $\mathrm{caps}(-l - 1/2)$ to $\mathrm{GL}_m(\mathbb{K})$ as a sum of mixed root derivatives crossing index $\kappa$ (`St_res`, `St_gain`), a Mellin/Laplace ODE $L^2$-inversion bound (`LaplaceTransformODEBound`) valid whenever the roots $r$ have real parts avoiding $[a' - \varepsilon, a + \varepsilon]$, and the iterative torus-exponent improvement $\sigma \mapsto \sigma' \ge \sigma - \frac{1}{4m^2}$ under double convolution (`St_low`, `St_step`, `ConvolutionImprovesBounds`) whenever all $z \in l$ have half-integer real parts!

**Main objects.**

- `GeneralLinearForms.ArchimedeanBounds.{HaarMeasureAndTestFunctionsExist, WeakInfinitesimalCharacterTranslates, CapelliOperatorSmoothEquivariant, LaplaceTransformODEBound, St_step, ConvolutionImprovesBounds}` (`ArchimedeanBounds.Statement:11`--`:35`): proposition bundles driving the local archimedean Selberg/Ramanujan bootstrap in `T573 TemperedEverywhere`. *New* analytic mechanism for archimedean temperedness: once `T609 GammaPoleCount` proves that every $z \in l$ has *half-integer* real part ($\mathrm{Re}(z) \in \frac{1}{2}\mathbb{Z}$), the shifted Capelli polynomial roots $-l - 1/2$ have *integer* real parts and therefore cannot lie inside the non-integer strip $(0, 1/2)$, allowing `LaplaceTransformODEBound` + `T622 PoincareParseval` to shave $\frac{1}{4m^2}$ off the Whittaker torus exponent $\sigma \in (0, 1/2)$ repeatedly until $\sigma \to 0^+$!

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 11 `Prop` signatures are proved in `T004 Proofs.ArchimedeanBounds.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ArchimedeanBounds.{St_res, St_gain, LaplaceTransformODEBound, St_step, ConvolutionImprovesBounds}` (`Statement:23`, `:25`, `:28`, `:32`, `:35`): gains a small-torus factor $\min(1, \|(t_\kappa / t_{\kappa+1})\|)$ upon applying $\mathrm{caps}(-l - 1/2)$ on $\mathrm{GL}_m(\mathbb{K})$; bounds $\int |d(x)|^2 \omega(x)^2\,dx \le \varepsilon^{-2|r|} \int |d'(x)|^2 \omega(x)^2\,dx$ whenever $\mathcal{L}d'(s) = \prod_{z \in r}(z - s)\mathcal{L}d(s)$ and $\mathrm{Re}(z) \notin (a' - \varepsilon, a + \varepsilon)$; improves `UniformTorusBound (dd \mathbb{K}) \sigma W` by $\Delta\sigma = \frac{1}{4m^2}$ across all $\sigma \in (0, 1/2)$ when `HasHalfIntegerRealPart` holds on $l$; and concludes `SmoothingImprovesBound \nu l r`.

**Uses and used by.** Imports `T573 TemperedEverywhere` (1 edge). Imported by `T004 Proofs` (5 edges) and `T573 TemperedEverywhere` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T649 `AutomorphicForms.GeneralLinear.RankinSelbergFunctionalEquation` (1 file, 37 lines, 12 declarations)

**What it builds.** Formulates the quantitative partial $\mathrm{GL}_{m+1} \times \mathrm{GL}_m$ Rankin--Selberg functional equation with controlled finite-exponential-sum bad-place prefactors $z(s)$ over totally real fields (`Statement`): it bounds the JPSS conductor order $q_v^a \le (\|D_v\|_v / \|t\|_v)^{f.n}$ (`St_up`), prepares global models of controlled modulus $M^{2 f.n}$ and deep character twists of level $N^2 \le M^{2\cdot 25^m}$ (`ControlledLevelTwist`, `ControlledLevelModelExists`, `St_tw`), proves the partial functional equation $\Lambda(1 - s)\, G_R(T, 1 - s) = G_L(T, 1 - s)\, z(s)\, Y'(s)$ where $z(s)$ is a finite exponential sum satisfying $\|z(s)\| \le C \exp\big(-(m(m+1)\cdot 2 \cdot 5^m \ln N)\,\mathrm{Re}(s)\big)$ (`PartialRankinSelbergFunctionalEquation`), and constructs arbitrarily deep integer-saturated bad sets $S$ (`St_set`).

**Main objects.**

- `GeneralLinearForms.LevelFunctionalEquation.HasClassLevelOnPlaces S M f`, `HasModelOfLevel S A f M b L \kappa`, `RSe S \gamma D B`, `RSx S \gamma T`, `IsSmallLevelAtPlaces S n N` (`RankinSelbergFunctionalEquation.Statement:13`--`:21`): existence of level-$M_v$ vectors in `InCuspidalClass f` at each $v \in S$; closed invariant level-$M$ subspaces carrying archimedean Whittaker model `MdK A L \mathcal{U} \kappa`; partial Rankin--Selberg functional equations with exponential-growth bound $B$ (`RSe`) or exact archimedean sum-parameters $T$ and finite exponential sum $z(s)$ (`RSx`); and smallness $\|N_u\|_u \|D_u\|_u < \|i\|_u$ for $1 \le i \le n$ on $S$. *New* quantitative bad-place exponential-sum functional equation (`RSx`) allowing `T663 AdditiveExponents` to read off archimedean Langlands parameters $T = \sum_\tau (\beta(\tau) + L(\tau))$ uniquely without computing ramified local Rankin--Selberg $\varepsilon$-factors!

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.RankinSelbergFunctionalEquation.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.LevelFunctionalEquation.{St_up, ControlledLevelModelExists, St_tw, PartialRankinSelbergFunctionalEquation, St_set}` (`Statement:23`, `:27`, `:28`, `:30`, `:33`): proves $q_v^a \le (\|D_v\|_v / \|t\|_v)^{f.n}$ when `Ord c a` and `HasLevelAlong v \iota_v t \varphi` hold; builds `HasModelOfLevel` at level $M^{2 g.n}$; twists by a deep `TwistingDatum S N a' \chi` ($\|N_v\|_v \le \|M_v^{25^m}\|_v$) to establish both `RSe` and `RSx` with $T = \sum_\tau \mathrm{entrySums}(\beta(\tau), L(\tau))$.

**Uses and used by.** Imports `T604 RankinSelbergExplicitLevels` (1 edge) and `T557 ProductsFromTransfers` (1). Imported by `T004 Proofs` (7 edges), `T663 AdditiveExponents` (1), `T690 InducedParameters` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T650 `AutomorphicForms.GeneralLinear.StandardLFunctions` (1 file, 37 lines, 9 declarations)

**What it builds.** Formulates entire/meromorphic continuation of standard partial $L$-functions $L^S(s, f)$ (`Continuation`) via mirabolic unfolding onto $\mathrm{GL}_1(\mathbb{A}_k)$ (`HasGLOneIntegralRepresentation`, `St_c1` for $n = 1$, `St_c3` for $n > 1$) rather than Godement--Jacquet matrix integrals: using weighted archimedean test vectors (`T683`) and uniform rapid decay (`T651`), it unfolds the standard $L$-function to a truncated $\mathrm{GL}_1$ quotient integral $\int_{\log|\det g| < 0} A_0(g) e^{(s - \kappa)\log|\det g|}\, d\mathrm{qm}_0 = J(s) + \frac{P}{s - s_0}$ ($\mathrm{Re}(s_0) = 1$, with $P = 0$ when $n > 1$), continues $L^S(s, f)$ to arbitrarily large discs $\{|s| < R\}$ (`StandardContinuationEstimate`), patches discs (`EntireOfLocalContinuations`), and concludes `StandardLFunctionsContinueEntire satakeSystemTheory k` and `DirichletMeans.EntStd` (`St_ent`).

**Main objects.**

- `GeneralLinearForms.StandardEntire.HasGLOneIntegralRepresentation S a \kappa \varepsilon`, `StandardLFunctionsContinueEntire \Theta k` (`StandardLFunctions.Continuation:22`, `:33`): representation of the partial standard Euler product $\prod_{v \notin S} \det(I - q_v^{-s}\mathrm{diag}(a_v))^{-1}$ via a $\mathrm{GL}_1$ unipotent-quotient integral admitting meromorphic continuation past $\mathrm{Re}(s) > -N$ for every $N \in \mathbb{N}$ with at most a simple pole at $\mathrm{Re}(s_0) = 1$; and entire zero-free-on-$\mathrm{Re}(s) \ge 1$ continuation of $L^S(s, a \times \mathbf{1})$ (`IsZeroFreePairContinuation S a one H u m`). *Variant* of Jacquet--Shalika's $\mathrm{GL}_n \to \mathrm{GL}_1$ mirabolic projection integral representation of $L^S(s, \pi)$, proving entireness for $n > 1$ directly from rapid decay of mirabolic Fourier coefficients (`FourierCoefficientDecay`, `StandardTestFamilyExists`).

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.StandardLFunctions.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.StandardEntire.{FourierCoefficientDecay, StandardTestFamilyExists, St_c1, St_c3, StandardContinuationEstimate, St_ent}` (`Continuation:14`, `:17`, `:27`--`:29`, `:34`): constructs a smooth cusp form $w$ matching the test tower $a_p$ for $p < m$ with rapid decay $\|\mathrm{co}_{c,m}(w)(\mathrm{up}(g))\| \le C e^{N \log|\det g|}$ for every $N$; establishes `HasGLOneIntegralRepresentation` at shift $\kappa = 0$ ($n = 1$) and $\kappa = (n - 1)/2$ ($n > 1$); and proves `St_ent`.

**Uses and used by.** Imports `T510 Background` (1 edge), `T636 PairGroupings` (1), `T683 WeightedTestVectors` (1), `T651 UniformDecay` (1), `T487 GammaMultiplicativity` (1). Imported by `T004 Proofs` (9 edges) and `T642 StandardFunctionalEquation` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T651 `AutomorphicForms.GeneralLinear.UniformDecay` (1 file, 37 lines, 6 declarations)

**What it builds.** Formulates parameter-uniform rapid-decay estimates for smooth families of cusp forms (`UniformRapidDecay`, `UniformCuspFormDecay`) and $C^\infty_c$ test-vector towers (`TestFamilyWithUniformDecay`), and deduces meromorphic continuation to $\mathbb{C}$ of the truncated unfolded integral $\int_{\log|\det g| < 0} A_0(g) e^{s \log|\det g|}\, d\mathrm{qm}(k, m, 0) = J(s) + \frac{P}{s - (1 + iu)}$ with entire $J(s)$ (`TruncatedIntegralContinues`, `UnfoldedIntegralContinuation`).

**Main objects.**

- `GeneralLinearForms.UniformDecay.UniformRapidDecay w`, `EulerProductContinuesToDisc S E s_0 \sigma_0 R`, `TruncatedIntegralContinues H s_0` (`UniformDecay.Statement:13`, `:15`, `:17`): uniform super-exponential determinant decay $\|w_x(g)\| \le C_N e^{N \log|\det g|}$ across $x \in \iota$ whenever $g^{-1}\xi \in \mathrm{box}(1)^m$ for some nonzero rational vector $\xi \in k^m \setminus \{0\}$; holomorphic continuation of $(s - s_0)\prod_{v \notin S} E_v(q_v^{-s})^{-1}$ to $\{|s| < R\}$; and entire + simple-pole decomposition $J(s) + P/(s - s_0)$ of $\int_{\log|\det g| < 0} H(g) e^{s \log|\det g|}\, d\mathrm{qm}_0$. *Same* classical Rankin--Selberg / Epstein-zeta Mellin splitting at $\log|\det g| = 0$, packaged uniformly across smooth test-vector families.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.UniformDecay.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.UniformDecay.{UniformCuspFormDecay, TestFamilyWithUniformDecay, UnfoldedIntegralContinuation}` (`Statement:20`, `:22`, `:31`): proves `UniformRapidDecay` for any family of level-$M$ smooth cusp forms with uniformly bounded sup and Sobolev norms `pN N`; constructs a compactly supported $C^\infty$ test family $v$ with uniform rapid decay after unipotent averaging $T$; and proves `TruncatedIntegralContinues (A 0) (1 + u * I)` for any unfolding tower `Tow A` matching $L(v(\mathrm{pinf} \circ \mathrm{lastRow}_4(g)))$ at $p = m - 1$.

**Uses and used by.** Imports `T603 MatrixZetaIntegrals` (1 edge) and `T545 RankinSelbergIntegrals` (1). Imported by `T004 Proofs` (3 edges), `T519 InducedSystems` (1), `T650 StandardLFunctions` (1), `T583 WeakTransferTowers` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T653 `AutomorphicForms.GeneralLinear.FiniteTemperedness` (1 file, 35 lines, 10 declarations)

**What it builds.** Formulates the $\delta = 0$ non-archimedean Ramanujan / temperedness closure at an arbitrary finite place $v$ (`Statement`), companion to `T619 BoundedCoefficients` ($\delta > 0$): finite-dimensionality of spans $K_0 \mathbb{C}[U_1, \dots, U_r] K_0$ generated by commuting operators (`St_alg`), existence of monic linear recurrences of uniform degree $d$ along torus rays $\mathrm{diag}(\varpi^l)\,\mathrm{diag}(\varpi I_i, I_{n-i})^j$ (`St_rec`, `RecurrenceSequenceGrowth`), polynomial growth $\|c(k_0 + j)\|^2 q_v^j \le C (j+1)^{2D} \sum_{i < D} \|c(k_0 + i)\|^2$ when the correlation series has no pole/zero in $|X| < \sqrt{q_v}$ (`St_42`), decomposition of any level-$M$ vector into `IsSimpleVector`s with factorizable local Whittaker functionals (`LevelVectorSumOfSimpleVectors`), and the deduction from `WPr k` + `Rb k 0` + `IsTemperedAtAlmostAllPlaces` that every vector $\psi \sim \varphi_0$ has Harish-Chandra $\Xi$-bounded matrix coefficients (`St_coef`), is almost square-integrable at $v$ (`HasAlmostSquareIntegrableCoefficient`), and satisfies the exact ramified Hecke bound $\|c\| \le q_v^{i(m+1-i)/2}$ on all $U_{v,i}$-eigenvalues (`St_endF`)!

**Main objects.**

- `GeneralLinearForms.FiniteTemperedness.{St_alg, St_rec, RecurrenceSequenceGrowth, LocalFunctionalEquationTempered, St_coef, St_endF}` (`FiniteTemperedness.Statement:10`--`:31`): proposition bundles proving $\delta = 0$ temperedness (`XiB \Xi c` and `HasAlmostSquareIntegrableCoefficient`) at ramified finite places. *New* elementary linear-recurrence + local-functional-equation proof of $p$-adic temperedness avoiding Bernstein--Zelevinsky classification of generic unitary duals of $\mathrm{GL}_n(k_v)$.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 10 `Prop` signatures are proved in `T004 Proofs.FiniteTemperedness.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.FiniteTemperedness.{St_rec, LevelVectorSumOfSimpleVectors, LocalFunctionalEquationTempered, St_coef, St_endF}` (`Statement:12`, `:20`, `:22`, `:29`, `:31`): proves uniform finite-degree recurrences on `LocalFunctionSpan v c f t`; uses `Rb k 0` (the $\delta = 0$ almost-everywhere Ramanujan bound) inside the $\mathrm{GL}_{m+1} \times \mathrm{GL}_m$ local functional equation to push the pole-free disc of `cf v \varpi (act \mu w) w'` all the way to radius $\sqrt{q_v}$; bounds all smooth matrix coefficients by Harish-Chandra's $\Xi$ (`XiB \Xi c`, keeping the $(1 + \log\|g\|)^d$ polynomial factor cleanly via $(j+1)^D$ in `St_42`!); and concludes $\|c\| \le q_v^{i(m+1-i)/2}$.

**Uses and used by.** Imports `T573 TemperedEverywhere` (1 edge). Imported by `T004 Proofs` (9 edges) and `T573 TemperedEverywhere` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T656 `AutomorphicForms.GeneralLinear.GlobalArchimedeanVectors` (1 file, 32 lines, 9 declarations)

**What it builds.** Bridges local archimedean Capelli/smoothing bounds (`T647 ArchimedeanBounds`) and global cuspidal equivalence classes (`InCuspidalClass f`) (`Statement`): sub-critical $L^2$-integrability $\int \|\mathrm{co}_{1,0}(w)(g)\|^2 e^{x \log|\det g|}\, d\mathrm{qm}_0 < \infty$ with exponent $x < 1$ (`UniformBoundSmoothCuspidalVectors`), Riesz representation on closed convolution-stable cuspidal subspaces (`RieszRepresentationCuspidalSpace`), construction of a global Riesz probe vector $p \sim \varphi$ satisfying an initial strict sub-convex torus bound $\sigma_0 < 1/2$ at every infinite place (`St_pkg`!), preservation of finite-place levels and Satake parameters under archimedean convolution (`ArchimedeanConvolutionPreservesLevel`), propagation of `WkI` across `InCuspidalClass` (`WeakInfinitesimalCharacterTransfer`), iterative promotion from `SmoothingImprovesBound` to `HasAlmostSquareIntegrableCoefficient P.j \psi` (`St_endI`), existence of smooth infinitesimal-character vectors (`St_vec`, `ArchimedeanVectorProperty`), and descent of `HalfIntegralAtInfinity` along `WeakInduction k K` (`TemperedAtInfinityOfWeakInduction`).

**Main objects.**

- `GeneralLinearForms.GlobalArchimedeanVectors.{UniformBoundSmoothCuspidalVectors, St_pkg, WeakInfinitesimalCharacterTransfer, St_endI, TemperedAtInfinityOfWeakInduction}` (`GlobalArchimedeanVectors.Statement:10`--`:29`): global-to-local archimedean vector bridge propositions. *New* Riesz-representation starting-bound construction (`St_pkg`): combining `UniformBoundSmoothCuspidalVectors` ($x < 1$, coming from the $s = 1$ Rankin--Selberg abscissa!) with Riesz representation produces a global vector $p \in \mathrm{InCuspidalClass}(f)$ with `UniformTorusBound (dd \mathbb{K}) \sigma_0` for *some* $\sigma_0 < 1/2$, supplying the vital strict inequality $\sigma_0 < 1/2$ needed to start the $\frac{1}{4m^2}$-step descent of `T647 St_step`!

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 9 `Prop` signatures are proved in `T004 Proofs.GlobalArchimedeanVectors.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.GlobalArchimedeanVectors.{UniformBoundSmoothCuspidalVectors, St_pkg, St_endI, ArchimedeanVectorProperty, TemperedAtInfinityOfWeakInduction}` (`Statement:10`, `:15`, `:25`, `:28`, `:29`): proves $x < 1$ weighted $L^2$-integrability of smooth Whittaker functions, extracts a global Riesz vector $p$ with $\sigma_0 < 1/2$ archimedean torus bound, iterates `SmoothingImprovesBound` to reach `HasAlmostSquareIntegrableCoefficient P.j \psi` at every infinite place, and descends `HalfIntegralAtInfinity` from $k$ to $K$ via `WeakInduction k K`.

**Uses and used by.** Imports `T573 TemperedEverywhere` (1 edge). Imported by `T004 Proofs` (4 edges) and `T573 TemperedEverywhere` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T661 `AutomorphicForms.GeneralLinear.HighlyRamifiedCharacters` (1 file, 28 lines, 5 declarations)

**What it builds.** Formulates deep additive-conductor Dirichlet character families modulo $M^{2j}$ (`Dch M j \chi`, `HighlyRamifiedCharacterFamily`) whose average vanishes outside $x \equiv \pm 1 \pmod{M^{2j-1}}$ (used across `T603`, `T663`, `T570` to kill singular-determinant terms in matrix Poisson summation and isolate bad-place exponential sums), together with an abstract Mellin/Laplace entire-continuation criterion (`St_ent`) producing an entire function $Z(s)$ satisfying $Z(s) = \int_X F(x) e^{s l(x)}\,d\mu$ and $Z(m - s) = \int_X F'(x) e^{s l(x)}\,d\mu$ from a test-function distributional symmetry $\int F(x)\rho(l(x)) = \int F'(x)\rho(-l(x)) e^{m l(x)}$.

**Main objects.**

- `GeneralLinearForms.DeepCharacters.Dch M j \chi`, `dc \chi v`, `IsPlacesOverModulus M S` (`HighlyRamifiedCharacters.Statement:11`, `:15`, `:16`): even Dirichlet characters modulo $M^{2j}$ restricting on $1 + M^j \mathbb{Z}$ to $y \mapsto \exp(2\pi i t y / M^j)$ with $\gcd(t, M) = 1$; their composition $\chi(N(\mathfrak{p}_v))$ on `Pl k`; and the exact finite place set $S = \{v \in \mathrm{Pl}(k) : M \in \mathfrak{p}_v\}$ ($M \ge 2$). *Same* classical Postnikov / $p$-adic logarithm conductor-$M^{2j}$ character families, paired with a clean measure-theoretic Bochner--Mellin entire-continuation lemma `St_ent`.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all `Prop` signatures below are proved in `T004 Proofs.HighlyRamifiedCharacters.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.DeepCharacters.{St_ent, HighlyRamifiedCharacterFamily}` (`Statement:18`, `:24`): proves entire continuation and strip growth $\|Z(s)\| \le \int \|F\| e^{\sigma l} + \int \|F'\| e^{\sigma l}$ ($\|s\| + m \le \sigma$) from test-function duality, and constructs nonempty finite sets $J$ of `Dch M j` characters ($M, j \ge 2$) satisfying $\sum_{\chi \in J} \chi(x) = 0$ whenever $M^{2j-1} \nmid (x - 1)$ and $M^{2j-1} \nmid (x + 1)$.

**Uses and used by.** Imports `T686 PeriodLemmas` (1 edge) and `T610 DirichletAnalysis` (1). Imported by `T004 Proofs` (2 edges), `T481 ArchimedeanModels` (1), `T509 ArchimedeanParameters` (1), `T519 InducedSystems` (1), `T603 MatrixZetaIntegrals` (1), `T020 NumberFields` (1), `T570 WhittakerExponentBound` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T662 `AutomorphicForms.GeneralLinear.SatakeUniqueness` (2 files, 28 lines, 4 declarations)

**What it builds.** Formulates uniqueness of the spherical Satake parameter multiset $a \in \mathrm{Multiset}(\mathbb{C})$ of a cusp form $f$ at a single finite place $v$ (`SatakeParametersUnique₂`: `Sat v f.\varphi a \to Sat v f.\varphi b \to a = b`) and extraction of global Satake parameter systems $w_j : \mathrm{Sys}(F)$ off $S$ for every cuspidal summand $W.f_j$ of a `RealIsobaricSum W` (`IsobaricMembersHaveSystems`, `Implications`).

**Main objects.**

- `GeneralLinearForms.SatakeUniqueness.{SatakeParametersUnique₂, IsobaricMembersHaveSystems}` (`Statement:14`, `:16`): single-place uniqueness of `Sat v f.\varphi a` (`112` cross-file refs in `T004` and `T360`!) and componentwise `Par (W.f j) S (w j)` extraction from `W.HasIsobaricSatakeParameters v (\gamma v)`. *Same* classical Satake isomorphism uniqueness (identifying the multiset $a$ from its elementary symmetric Hecke eigenvalues $e_1(a), \dots, e_n(a)$ when $f.\varphi \neq 0$).

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 4 `Prop` signatures are proved in `T004 Proofs.SatakeUniqueness.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.SatakeUniqueness.{SatakeParametersUnique₂, IsobaricMembersHaveSystems}` (`Statement:14`, `:16`): proves `a = b` from `Sat v f.\varphi a` and `Sat v f.\varphi b`, and constructs `Par (W.f j) S (w j)` for all $j : \mathrm{Fin}(W.r)$.

**Uses and used by.** Imports `T610 DirichletAnalysis` (1 edge), `T695 ClosedFamilies` (1), `T686 PeriodLemmas` (1), `T637 SatakeSystems` (1), `T510 Background` (1). Imported by `T004 Proofs` (80 edges!), `T578 LocalIntertwining` (1), `T665 NormTwist` (1), `T563 SphericalVectors` (1), `T618 SphericalZetaIntegral` (1), `T583 WeakTransferTowers` (1).

**Results fed.** Both modules lie in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T663 `AutomorphicForms.GeneralLinear.AdditiveExponents` (1 file, 27 lines, 9 declarations)

**What it builds.** Formulates additivity of complex archimedean Langlands exponents $L(\tau).\mathrm{map}(\mathrm{Prod.snd})$ across weak Rankin--Selberg products $c \times d \leadsto W$ over totally real fields (`Statement`: `St_all`, `St_add`, `WeakProductExponentsAdd := ExponentsAdd`). It proves that a functional-equation Gamma-ratio identity $G_R(R, s)\, G_L(T, s)\, z(1 - s) = e^{b s} G_L(R, s)\, G_R(T, s)$ with a *finite exponential sum* $z$ uniquely determines the exponent multiset $R.\mathrm{map}(\mathrm{Prod.snd}) = T.\mathrm{map}(\mathrm{Prod.snd})$ (`GammaFactorIdentityDeterminesExponents`), pads lower-rank forms by trivial $\mathrm{GL}_1$ parameters (`St_pad`) to match ranks for `T649`'s $\mathrm{GL}_{m+1} \times \mathrm{GL}_m$ functional equation `RSx` under deep `Dch N j \chi` twists (`FormPairStatement`), and separates individual real places $\tau : k \hookrightarrow \mathbb{C}$ from $\sum_\tau$ (`St_all` $\to$ `St_add`).

**Main objects.**

- `GeneralLinearForms.AdditiveExponents.ex L`, `Add X` (`AdditiveExponents.Statement:10`, `:19`): projection of `List CharacterEntry` ($\mathbb{Z} \times \mathbb{C}$) to its complex exponent multiset in $\mathbb{C}$, and the higher-order relation `Add X` comparing $\sum_i (\mathrm{ex}(L_i(\tau)) + W.x_i)$ against the pairwise sum $\mathrm{ex}(L_c(\tau)) + \mathrm{ex}(L_d(\tau))$ for a weak product `IsWeakProduct c d W`. *New* analytic determination of archimedean tensor-product Langlands parameters via `GammaFactorIdentityDeterminesExponents` (poles/zeros of $\Gamma_{\mathbb{R}}$ are arithmetic progressions along $\mathbb{R}$, whereas a nonzero finite exponential sum $z(1 - s)$ cannot cancel infinitely many vertical/horizontal pole lattices!).

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 9 `Prop` signatures are proved in `T004 Proofs.AdditiveExponents.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.AdditiveExponents.{GammaFactorIdentityDeterminesExponents, ExponentsOfRelatedForms, FormPairStatement, St_all, St_add, WeakProductExponentsAdd}` (`Statement:11`, `:12`, `:16`, `:22`--`:24`): proves uniqueness of complex Gamma exponents modulo finite exponential sums, invariance and conjugation of `ex (L \tau)` under `Same` and contragredients, rank-padded `RSx` functional equations for any pair $f.n \le g.n$ twisted by `Dch N j \chi`, and embedding-by-embedding exponent additivity `ExponentsAdd`.

**Uses and used by.** Imports `T649 RankinSelbergFunctionalEquation` (1 edge). Imported by `T004 Proofs` (9 edges) and referenced in `T360 EveryPlace` (7 declaration refs).

**Results fed.** Consumed via `T004 Proofs` and `T360 EveryPlace.Assembly` on the main archimedean parameter-additivity route feeding the global `Results.*` theorems.

---

### T665 `AutomorphicForms.GeneralLinear.NormTwist` (2 files, 25 lines, 2 declarations)

**What it builds.** Formulates existence and simultaneous Satake + infinitesimal-character shift of imaginary determinant-norm twists $f \otimes |\det|^{it}$ ($t \in \mathbb{R}$) of any cusp form $f$ over a number field $F$ (`Statement`, `Reduction`): given `Par f S a`, there exists $f'$ of the same rank $f.n$ with `Par f' S (tw a (fun v => q_v^{-it}))` and archimedean infinitesimal characters shifted by $+it$ at every embedding $\tau : F \hookrightarrow \mathbb{C}$ (`St_twInf`).

**Main objects.**

- `GeneralLinearForms.NormTwist.{St_twInf, NormTwistReduction}` (`Statement:13`; `Reduction:5`): imaginary determinant-twist existence proposition and its explicit 6-premise reduction to `GodementJacquet.DetTwistInfinitesimalCharacter` and `AdelicAnalysis`. *Same* classical unitary twist $\pi \mapsto \pi \otimes |\det|_{\mathbb{A}}^{it}$.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; both `Prop` signatures are proved in `T004 Proofs.NormTwist.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.NormTwist.St_twInf` (`Statement:13`): for any $f : \mathrm{Form}(F)$ with `Par f S a` and $t \in \mathbb{R}$, produces $f' : \mathrm{Form}(F)$ with $f'.n = f.n$, Satake parameters $q_v^{-it} a_v$ off $S$, and infinitesimal characters $l_\tau + it$.

**Uses and used by.** Imports `T662 SatakeUniqueness` (1 edge), `T637 SatakeSystems` (1), `T510 Background` (1), `T505 GodementJacquet` (1). Imported by `T004 Proofs` (1 edge), `T557 ProductsFromTransfers` (1), `T642 StandardFunctionalEquation` (1).

**Results fed.** `Statement` lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T666 `AutomorphicForms.GeneralLinear.TwistsAndConjugates` (1 file, 25 lines, 5 declarations)

**What it builds.** Formulates basic functorial operations on `Form k` at unramified places (`Statement`): existence of uniformizers and determinant/scalar-diagonal compatibility between $\mathrm{GL}_n(k_v)$ and $\mathrm{GL}_1(\mathbb{A}_k)$ (`UniformiserAndDetCompatibility`), existence of the trivial $\mathrm{GL}_1$ form `{1}` (`St_one`), complex-conjugate / contragredient cusp forms $a \mapsto a.\mathrm{map}(\mathrm{conj})$ (`ConjugateFormExists`), unitary central-character $\mathrm{GL}_1$ forms $\{a.\mathrm{prod}\}$ with $\|a.\mathrm{prod}\| = 1$ (`St_det`), and $\mathrm{GL}_n \times \mathrm{GL}_1$ character-twisted cusp forms $a \mapsto a.\mathrm{map}(\cdot * z)$ (`St_tw`).

**Main objects.**

- `GeneralLinearForms.TwistsAndConjugates.{UniformiserAndDetCompatibility, St_one, ConjugateFormExists, St_det, St_tw}` (`TwistsAndConjugates.Statement:10`, `:18`--`:21`): the five algebraic symmetry propositions of `Form k` (`UniformiserAndDetCompatibility` has `80` cross-file refs). *Same* classical trivial character, contragredient $\tilde{\pi} \cong \bar{\pi}$ (for unitary central character), central character $\omega_\pi$, and $\mathrm{GL}_1$-twist $\pi \otimes \chi$.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 5 `Prop` signatures are proved in `T004 Proofs.TwistsAndConjugates.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.TwistsAndConjugates.{UniformiserAndDetCompatibility, ConjugateFormExists, St_det, St_tw}` (`Statement:10`, `:19`--`:21`): establishes `hecke v (blockScalarDiagonal n t) \varphi g = \varphi(g \cdot \iota_v(t I_n))` on $K_v$-fixed forms, and constructs conjugate, central-character (`\|a.prod\| = 1`), and $\mathrm{GL}_1$-twisted cusp forms.

**Uses and used by.** Imports `T640 NumberFieldPlaces` (1 edge). Imported by `T004 Proofs` (23 edges), `T528 ConverseTheoremPreliminaries` (1), `T634 IsobaricUniqueness` (1), `T608 PrimeOrderCharacters` (1), `T545 RankinSelbergIntegrals` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T667 `AutomorphicForms.GeneralLinear.CharacterExtension` (1 file, 24 lines, 7 declarations)

**What it builds.** Formulates Pontryagin character separation and extension on compact Hausdorff abelian groups (`St_gr`, `CompactGroupCharacterExtension`) and applies them to the compact norm-$1$ idele class quotient $(\mathbb{A}_k)^\times / \langle k^\times, \mathrm{zr}_k(T)\rangle$ (`lat`, `LatticeClosedCocompact`) to prove that every idele class character `IsChar \chi` on $k$ extends along any field extension $k \hookrightarrow k'$ to an idele class character `IsChar \mu` on $k'$ with $\mu \circ \iota_u = \chi$ (`St_inj`, `IdeleCharacterExtension₂`), and defines a $\mathrm{GL}_1$ cuspidal system in `satakeSystemTheory` (`CharacterCuspidalSystem`).

**Main objects.**

- `GeneralLinearForms.Rx.lat k T` (`CharacterExtension.Statement:15`): the subgroup $k^\times \cdot \langle \mathrm{zr}_k(T)\rangle \le (\mathbb{A}_k)^\times$ generated by principal ideles and a positive real scaling ray $T > 0$ (referenced directly in `Results` / `T004`). *Same* classical Fujisaki/cocompactness lemma for the idele class group and Pontryagin character extension along $C_k \hookrightarrow C_{k'}$ (note that $k'^\times \cap \mathbb{A}_k^\times = k^\times$, `St_inj`!).

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 6 `Prop` signatures are proved in `T004 Proofs.CharacterExtension.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.Rx.{CompactGroupCharacterExtension, LatticeClosedCocompact, St_inj, IdeleCharacterExtension₂, CharacterCuspidalSystem}` (`Statement:12`, `:16`, `:17`, `:19`, `:20`): proves compactness of $(\mathbb{A}_k)^\times / \mathrm{lat}(k, T)$ for $T > 0$, injectivity of $(\mathbb{A}_k)^\times / k^\times \to (\mathbb{A}_{k'})^\times / k'^\times$ via $\mathbb{A}_k \cap k' = k$ (`St_inj`), Pontryagin extension of any `IsChar \chi` from $k$ to $k'$ (`IdeleCharacterExtension₂`), and `satakeSystemTheory.Cusp S (ch e)` for every idele class character.

**Uses and used by.** Imports `T545 RankinSelbergIntegrals` (1 edge). Imported by `T004 Proofs` (7 edges), `T695 ClosedFamilies` (1), `T635 Group01` (1), `T632 TwistsAndSmoothing` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems (and `Rx.lat` is referenced directly in `Results`).

---

### T668 `AutomorphicForms.GeneralLinear.PlacesAndEmbeddings` (1 file, 24 lines, 6 declarations)

**What it builds.** Formulates the Galois-theoretic fiber combinatorics of finite places along non-Galois intermediate field embeddings $k \subset E \xrightarrow{g} L$ inside a Galois closure $L/k$ (`Statement`): cyclicity of the unramified decomposition group generated by Frobenius $\sigma$ of order $f(P/k)$ (`Frb`, `FrobeniusUnramifiedDecompositionGroupCyclic`), functoriality and inertia-degree multiplicativity of the place pullback `gU g P` (`PlacesAlongEmbeddingTower`, `PlacesFromEmbeddingsSurjective`), the Frobenius fixed-point divisibility criterion $(\forall x,\, \sigma^j(g(x)) = g(x)) \leftrightarrow f(g^*P / k) \mid j$ (`St_fix`), and exact fiber cardinality $\#\{g : E \to_k L \mid g^*P = w\} = f(w/k)$ (`St_fib`)!

**Main objects.**

- `GeneralLinearForms.PlacesAndEmbeddings.Frb k P \sigma` (`PlacesAndEmbeddings.Statement:10`): asserts that the stabilizer $\{\tau \in \mathrm{Gal}(L/k) : \tau P = P\}$ is the cyclic subgroup $\langle \sigma \rangle$ of order $f(P/k)$. *Same* classical double-coset / Mackey decomposition of $\mathrm{Hom}_k(E, L)$ under the decomposition group $D_{P/k} = \langle \mathrm{Frob}_P \rangle$, which underlies Brauer-induction and non-Galois base-change / automorphic-induction Euler-factor identities (`T616 St_mk`).

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 5 `Prop` signatures are proved in `T004 Proofs.PlacesAndEmbeddings.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.PlacesAndEmbeddings.{FrobeniusUnramifiedDecompositionGroupCyclic, PlacesAlongEmbeddingTower, PlacesFromEmbeddingsSurjective, St_fix, St_fib}` (`Statement:12`, `:13`, `:16`, `:18`, `:20`): outside any integer-saturated ramification set `OvN N T`, proves existence of a decomposition-group generator `Frb k P \sigma`, surjectivity of $g \mapsto g^*P$ onto $\{w \in \mathrm{Pl}(E) : w|_k = P|_k\}$, $(\sigma^j \circ g = g) \iff f(g^*P/k) \mid j$, and fiber size $f(w/k)$.

**Uses and used by.** Imports `T550 RecurrencesAndSeparation` (1 edge) and `T521 EisensteinSums` (1). Imported by `T004 Proofs` (7 edges) and `T645 FieldFamilies` (1).

**Results fed.** Consumed via `T645 FieldFamilies`, `T004 Proofs`, and `T360 EveryPlace.Assembly` on the non-Galois field-family transfer route feeding the general-number-field `Results.*` theorems.

---

### T672 `AutomorphicForms.GeneralLinear.TemperedSphericalParameters` (1 file, 22 lines, 4 declarations)

**What it builds.** Closes the final step of the archimedean Ramanujan--Selberg / Selberg eigenvalue $1/4$ conjecture for spherical vectors (`Statement`: `SphericalParametersImaginary := LastSphT`): given a continuous $K_\infty$-spherical matrix coefficient $c : \mathrm{GL}_n(\mathbb{K}) \to \mathbb{C}$ ($c(1) \neq 0$) with unitary central character, weak infinitesimal character $l$, and $L^p(\mathrm{SL}_n(\mathbb{K}))$-integrability for *all* $p > 2$ (established in `T573`/`T656`!), `St_int` shows that the local archimedean Godement--Jacquet integral $\int_{\|x_{a,b}\| \le R} \|c(x)\|\, \|\det x\|^{d_\mathbb{K}(\sigma + (n-1)/2)}\, d\nu(x)$ converges for *every* $\sigma > 0$, forcing $\mathrm{Re}(z) \ge 0$ for every $z \in l$ (`St_loc`, `TemperedSphericalParametersGlobal`), which combined with contragredient symmetry $-l = \bar{l}$ forces $\mathrm{Re}(z) = 0$ (purely imaginary spherical Langlands parameters)!

**Main objects.**

- `GeneralLinearForms.TemperedSphericalParameters.{St_int, St_loc, TemperedSphericalParametersGlobal, SphericalParametersImaginary}` (`TemperedSphericalParameters.Statement:12`, `:15`, `:18`, `:19`): the four propositions converting $L^{2+\varepsilon}(\mathrm{SL}_n(\mathbb{K}))$ matrix-coefficient integrability into $\mathrm{Re}(z) \ge 0$ and $\mathrm{Re}(z) = 0$ (`LastSphT`). *New* direct Godement--Jacquet ball-integrability proof of $\mathrm{Re}(\mu_j) = 0$ avoiding Harish-Chandra's spherical Plancherel / Kostant--Helgason classification of unitary spherical duals!

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 4 `Prop` signatures are proved in `T004 Proofs.TemperedSphericalParameters.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.TemperedSphericalParameters.{St_int, St_loc, TemperedSphericalParametersGlobal, SphericalParametersImaginary}` (`Statement:12`, `:15`, `:18`, `:19`): proves convergence of the truncated matrix-ball integral for all $\sigma > 0$ from $c \in \bigcap_{p > 2} L^p(\mathrm{SL}_n(\mathbb{K}))$ via polar/determinant slicing, deduces $\mathrm{Re}(z) \ge 0$ for all $z \in l$ from analyticity of the local Capelli--Godement--Jacquet zeta integral on $\mathrm{Re}(s) > 0$, and concludes `LastSphT` ($\mathrm{Re}(z) = 0$, i.e.\ Selberg's $1/4$ conjecture!).

**Uses and used by.** Imports `T510 Background` (1 edge), `T563 SphericalVectors` (1), `T616 ExactTransfers` (1). Imported by `T004 Proofs` (5 edges) and `T360 EveryPlace` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems (directly feeding `Results.ramanujan_selberg` and `Results.eigenvalue_one_quarter_implies_artin`).

---

### T673 `AutomorphicForms.GeneralLinear.TraceMeans` (1 file, 22 lines, 5 declarations)

**What it builds.** Formulates Satake trace orthogonality, word-product decomposition, and equidistribution / Sato--Tate limit laws as $\sigma \to 1^+$ (`Statement`): $\lim_{\sigma \to 1^+} \mathrm{mean}_S(\sigma, v \mapsto \mathrm{tr}(a_v)\overline{\mathrm{tr}(b_v)}) = \delta_{a =_S b}$ for tempered cuspidal systems (`St_mean`), refined multiplicity one (`RefinedMultiplicityOneStatement := RefinedMultiplicityOne`), expansion of any finite word product $\prod_{a \in w} \mathrm{tr}(a_v)$ of tempered cuspidal traces into a positive-integer sum $\sum_{c \in m} \mathrm{tr}(c_v)$ of tempered cuspidal traces under `ProdOff` (`St_word`), a Stone--Weierstrass moment-to-continuous-function limit criterion on compact balls $[-R, R]^r \subset \mathbb{C}^r$ (`WeightedSumsLimitCriterion`), and the joint Satake trace-distribution law (`St_law := SysLaw`, feeding `Results.words` and Sato--Tate in `Results.grandRiemann`!).

**Main objects.**

- `GeneralLinearForms.TraceMeans.{St_mean, RefinedMultiplicityOneStatement, St_word, WeightedSumsLimitCriterion, St_law}` (`TraceMeans.Statement:12`--`:19`): the five propositions turning exact tensor products + unramified Ramanujan $\|z\| = 1$ into Hermann Weyl / Serre equidistribution of Frobenius/Satake traces. *Same* classical Serre moment method for Sato--Tate equidistribution (`WeightedSumsLimitCriterion` applies polynomial `*`-algebra density on $\|x_v\| \le R$ once all monomial moments $\prod_i x_{v,i}^{e_i} \overline{x_{v,i}}^{e'_i}$ have Abelian limits as $\sigma \to 1^+$ via `St_word` + `St_mean`).

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 5 `Prop` signatures are proved in `T004 Proofs.TraceMeans.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.TraceMeans.{St_mean, St_word, WeightedSumsLimitCriterion, St_law}` (`Statement:12`, `:15`, `:17`, `:19`): proves Abelian log-norm mean orthonormality $\delta_{a =_S b}$ at $\sigma \to 1^+$, decomposes arbitrary trace products into cuspidal trace sums, passes from polynomial `*`-moments to arbitrary continuous test functions $\varphi : \mathbb{C}^r \to \mathbb{C}$, and establishes `RefinedMultiplicityOne` and `SysLaw`.

**Uses and used by.** Imports `T682 TemperedProducts` (1 edge), `T597 SolubleTowers` (1), `T510 Background` (1). Imported by `T004 Proofs` (6 edges) and `T360 EveryPlace` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems (directly feeding `Results.words`, `Results.cusp_forms_are_covers`, and Sato--Tate in `Results.riemann_hypothesis_automorphic_and_sato_tate`).

---

### T677 `AutomorphicForms.GeneralLinear.LiftsWithoutProducts` (1 file, 21 lines, 4 declarations)

**What it builds.** Formulates exact local Iwahori-parameter compatibility of weak base change $f \leadsto D$ (`St_c6G`: `WeakLiftInductionConsequencesHold`, `St_Thm := LastThm`) *without* assuming weak Rankin--Selberg products `WPr k` on the base field $k$ (`Statement`)! Compare `T616 WeakLiftLocalParameters`, which assumed `WPr k`: here `PoleOrderSumOfProducts` uses `WeakInduction k K` (whose induced sum $\mathrm{Ind}_k^K(\mathbf{1}_K)$ decomposes as an isobaric sum $\bigoplus_{i=1}^r c_i$ over $k$) together with the projection formula `T597 TwistedLiftInductionPoleOrders` to equate the local rational-zeta pole-order sum $\sum_i o'_i(z q_v^{W.x_i}) = \sum_i \sum_{b \in \beta} o_i(z/b)$, proving that $D$ is unitary of rank $f.n$ and carries the $f(w/k)$-th power Iwahori parameters $\alpha_j^{f(w/k)}$ at every prime $w$ of $K$ from `WeakInduction k K` alone!

**Main objects.**

- `GeneralLinearForms.LiftsWithoutProducts.{PoleOrderSumOfProducts, St_c6G, WeakLiftInductionConsequencesHold, St_Thm}` (`LiftsWithoutProducts.Statement:12`--`:18`): `WPr`-free local-parameter upgrade for weak base change and final global assembly `LastThm`. *New* dependency-breaking step removing the `WPr k` hypothesis from base-change local compatibility by substituting the finite components $c_i$ of $\mathrm{Ind}_k^K(\mathbf{1}_K)$ in place of a general product $f \times f'$.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 4 `Prop` signatures are proved in `T004 Proofs.LiftsWithoutProducts.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.LiftsWithoutProducts.{PoleOrderSumOfProducts, St_c6G, WeakLiftInductionConsequencesHold, St_Thm}` (`Statement:12`, `:15`, `:17`, `:18`): proves additive local pole-order matching for $(c_1 \boxplus \dots \boxplus c_r) \times d \leadsto W$ at an Iwahori place of $d$, deduces `ExactTransfers.HasIwahoriParameters D w (\alpha.map (\cdot^{f(w/k)}))` for any weak lift $D$ under `WeakInduction k K` alone, and concludes `WeakLiftInductionConsequences` and `LastThm`.

**Uses and used by.** Imports `T510 Background` (1 edge), `T619 BoundedCoefficients` (1), `T616 ExactTransfers` (1). Imported by `T004 Proofs` (4 edges) and `T631 SelbergClass` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T631 SelbergClass`, `T360 EveryPlace`, and `T004 Proofs`.

---

### T678 `AutomorphicForms.GeneralLinear.PrimePowerSums` (1 file, 21 lines, 3 declarations)

**What it builds.** Formulates the basic divergence and tail-convergence facts for prime-power von Mangoldt series over a number field $F$ (`Statement`): divergence of the degree-one prime log-norm harmonic series $\sum_{v \in \mathrm{Pl}(F)} (\log q_v) q_v^{-1} = \infty$ under `Θ.Ok` (`LogNormSeriesDiverges`, proved from the $s = 1$ pole of $\zeta_F(s) = L(s, \mathbf{1} \times \mathbf{1})$!), convergence of $\sum_{(v,r)} (\log q_v) q_v^{-rt}$ for all $t > 1$, and convergence of the truncated higher-prime-power tail $\sum_{r \ge n} (\log q_v) q_v^{-r\sigma} < \infty$ whenever $\sigma > 0$ and $n\sigma \ge 2$ (`PrimePowerLogSumsConverge`), plus the moment weight `PowerSumWeight a k e p`.

**Main objects.**

- `GeneralLinearForms.PrimePowerSums.PowerSumWeight a k e p` (`PrimePowerSums.Statement:13`): the non-negative prime-power weight $Q_p(p)^{-2e} \|\mathrm{ps}_1(a, p)\|^{2k} \in \mathbb{R}_{\ge 0}$ used in high-moment $2k$-th power Satake-exponent bounds (`T521 EisensteinSums` / `T637 SatakeSystems`). *Same* classical Dedekind-zeta prime-power tail convergence ($r \ge \lceil 2/\sigma\rceil$ converges down to $\sigma > 0$).

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; both `Prop` signatures are proved in `T004 Proofs.PrimePowerSums.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.PrimePowerSums.{LogNormSeriesDiverges, PrimePowerLogSumsConverge}` (`Statement:16`, `:17`): proves $\neg\,\mathrm{Summable}(v \mapsto (\log q_v) q_v^{-1})$ and summability of $\sum_{r \ge n} (\log q_v) q_v^{-r\sigma}$ whenever $n\sigma \ge 2, \sigma > 0$.

**Uses and used by.** Imports `T641 PrimePowerMeans` (1 edge) and `T637 SatakeSystems` (1). Imported by `T004 Proofs` (3 edges) and `T521 EisensteinSums` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T679 `AutomorphicForms.GeneralLinear.SaturatedPlaceSets` (2 files, 20 lines, 2 declarations)

**What it builds.** Formulates the `Prop` interface (`Statement`, `Implication`) asserting that every finite set of places $S \subset \mathrm{Pl}(K)$ of a number field $K$ is contained in a rational-integer-divisibility saturated set `LevelPlaces S'` (`St_sat`), reduced in `Implication` to `NumberFieldPlaces.St_q1` and `St_q3` (compare `T644 FieldClassBasics.exists_superset_levelPlaces` for `FieldClass.LevelPlaces`).

**Main objects.**

- `GeneralLinearForms.SaturatedPlaceSets.{St_sat, SaturatedPlaceSetsImplication}` (`Statement:9`; `Implication:5`): cofinality of `LevelPlaces` in `Finset (Pl K)` and its reduction to `St_q1` and `St_q3`. *Same* elementary Dedekind-prime saturation by rational integer norms.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; both `Prop` signatures are proved in `T004 Proofs.SaturatedPlaceSets.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.SaturatedPlaceSets.St_sat` (`Statement:9`): $\forall K,\, \forall S : \mathrm{Finset}(\mathrm{Pl}\,K),\, \exists S' \supseteq S,\, \mathrm{LevelPlaces}(S')$.

**Uses and used by.** Imports `T640 NumberFieldPlaces` (1 edge) and `T510 Background` (1). Imported by `T004 Proofs` (4 edges), `T597 SolubleTowers` (1), `T642 StandardFunctionalEquation` (1).

**Results fed.** `Statement` lies in the import closure of 16+ `Results.*` theorems via `T360 EveryPlace` and `T004 Proofs`.

---

### T681 `AutomorphicForms.GeneralLinear.RationalPlaces` (1 file, 18 lines, 1 declaration)

**What it builds.** Formulates the canonical bijection `e : Nat.Primes \simeq Pl \mathbb{Q}` between rational prime numbers $p$ and finite places of $\mathbb{Q}$, matching `Ideal.absNorm (e p).asIdeal = p`, divisibility $(n : \mathcal{O}_{\mathbb{Q}}) \in \mathfrak{p}_{e(p)} \leftrightarrow p \mid n$, and the number-field quadratic residue symbol `quadraticSymbolNat n (e p)` with Mathlib's classical Jacobi/Legendre symbol $J(n \mid p)$ at odd primes $p \neq 2$ (`RationalPlacesAndJacobiSymbol`).

**Main objects.**

- `GeneralLinearForms.RationalPlaces.RationalPlacesAndJacobiSymbol` (`RationalPlaces.Statement:15`): the single bridge proposition identifying `Pl \mathbb{Q}` and `quadraticSymbolNat` with `Nat.Primes` and Mathlib's `jacobiSym` $J(n \mid p)$. *Same* classical $\mathrm{Spec}(\mathbb{Z}) \setminus \{(0)\} \cong \mathrm{Primes}$ and Legendre-symbol identification.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; proved in `T004 Proofs.RationalPlaces.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.RationalPlaces.RationalPlacesAndJacobiSymbol` (`Statement:15`): constructs $e : \mathrm{Nat.Primes} \simeq \mathrm{Pl}\,\mathbb{Q}$ preserving norms, prime divisibility, and $J(n \mid p)$ for $p \neq 2$.

**Uses and used by.** Imports `T690 InducedParameters` (1 edge), `T510 Background` (1), `T583 WeakTransferTowers` (1), `T638 ComplexPlaces` (1), `T516 ArchimedeanRankinSelberg` (1), `T494 ArchimedeanConverse` (1). Imported by `T004 Proofs` (2 edges) and referenced in `T360 EveryPlace` (1 ref).

**Results fed.** Consumed via `T004 Proofs` and `T360 EveryPlace.Assembly` to bridge classical $\mathbb{Q}$ primes/characters with `Pl \mathbb{Q}` in the base case of the global `Results.*` assembly.

---

### T682 `AutomorphicForms.GeneralLinear.TemperedProducts` (1 file, 18 lines, 1 declaration)

**What it builds.** Formulates unitary purity (zero real shifts $x_i = 0$) of the cuspidal isobaric decomposition of a Rankin--Selberg product $a \otimes b$ inside any `CuspFormTheory` $\Theta$ (`Statement`: `St_h0`): once $\Theta$ has exact products off $S$ (`ProdOff \Theta S`) and one factor $b$ is unramified-tempered ($\|z\| = 1$ for all $z \in b_v, v \notin S$), *every* shifted cuspidal summand $(x_i, c_i) \in m$ in `Tm \Theta S a b m` must have real shift $x_i = 0$!

**Main objects.**

- `GeneralLinearForms.TemperedProducts.St_h0` (`TemperedProducts.Statement:15`): asserts under `Θ.Ok` and `ProdOff \Theta S` that `Tm \Theta S a b m` and ($\forall v \notin S, \forall z \in b_v, \|z\| = 1$) imply $\forall x \in m, x.1 = 0$ (meaning $a \otimes b$ decomposes as a *purely unitary* unshifted sum of cuspidal systems, with zero Speh / residual shifts!). *Same* classical consequence of the Ramanujan conjecture for $\mathrm{GL}_n \times \mathrm{GL}_m$ Langlands tensor products (proved by comparing the self-pair pole of $(a \otimes b) \times \overline{(a \otimes b)}$ via `T636 PairGroupings.St_pole`).

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; proved in `T004 Proofs.TemperedProducts.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.TemperedProducts.St_h0` (`Statement:15`): proves $x_i = 0$ for every summand $(x_i, c_i)$ of $a \otimes b$ when $b$ has unit-circle Satake parameters off $S$.

**Uses and used by.** Imports `T690 InducedParameters` (1 edge), `T510 Background` (1), `T583 WeakTransferTowers` (1), `T638 ComplexPlaces` (1), `T516 ArchimedeanRankinSelberg` (1), `T494 ArchimedeanConverse` (1). Imported by `T004 Proofs` (1 edge) and `T673 TraceMeans` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems (feeding `T673 TraceMeans.St_word`, `Results.words`, and `Results.functoriality_all_representations`).

---

### T683 `AutomorphicForms.GeneralLinear.WeightedTestVectors` (1 file, 18 lines, 1 declaration)

**What it builds.** Refines `T617 SmoothVectorFamilyExistence` (`Statement`) by proving that for $0 < m < n$, a closed archimedean-translation-invariant subspace $V \subset \mathrm{AdelicBoundedContinuous}(k, n)$ containing a smooth vector $\varphi \in V$ admits a $C^\infty_c$ test-vector family $v$ (`IsSmoothTestVectorFamily`) such that for *every* smooth weight $\rho \in C^\infty((\mathbb{R} \otimes_{\mathbb{Q}} k)^m, \mathbb{C})$, the weighted mirabolic tower $\rho(\mathrm{lastRow}_4(g))\, \mathrm{co}_{c,p}(v(\mathrm{lastRow}_4(g)))(\mathrm{up}(j_E(g)) y)$ ($p < m$) is realized on $\{y_\infty = 1\}$ by a *single* smooth vector $w \in V$ (`WeightedArchimedeanTestVectors`)!

**Main objects.**

- `GeneralLinearForms.WeightedTestVectors.WeightedArchimedeanTestVectors` (`WeightedTestVectors.Statement:12`): realization of arbitrary $C^\infty$ last-row multipliers $\rho(\mathrm{lastRow}_4(g))$ inside $V$ across all mirabolic levels $p < m$ ($m < n$). *Same* classical Jacquet--Piatetski-Shapiro--Shalika Kirillov-model closure under multiplication by smooth functions of the mirabolic bottom row when $m < n$.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; proved in `T004 Proofs.WeightedTestVectors.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.WeightedTestVectors.WeightedArchimedeanTestVectors` (`Statement:12`): produces `IsSmoothTestVectorFamily X h.le V \varphi \varepsilon v` realizing $\rho(\mathrm{lastRow}_4(g))$ via a single smooth vector $w \in V$ for every $\rho \in C^\infty((\mathbb{R} \otimes_{\mathbb{Q}} k)^m, \mathbb{C})$.

**Uses and used by.** Imports `T545 RankinSelbergIntegrals` (2 edges) and `T598 EulerProductPoles` (1). Imported by `T004 Proofs` (4 edges) and `T650 StandardLFunctions` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T650 StandardLFunctions`, `T360 EveryPlace`, and `T004 Proofs`.

---

### T686 `AutomorphicForms.GeneralLinear.PeriodLemmas` (1 file, 17 lines, 1 declaration)

**What it builds.** Defines the single-place right-factorizability predicate `Fa v \omega P` (`FactorizableFunctions`) asserting that a global adelic function $P : \mathrm{GL}_n(\mathbb{A}_k) \to \mathbb{C}$ splits off a local factor $\omega : \mathrm{GL}_n(k_v) \to \mathbb{C}$ at $v$ via $P(h \cdot \iota_v(y)) = P(h)\,\omega(y)$ whenever $h_v = 1$.

**Main objects.**

- `GeneralLinearForms.PeriodLemmas.Fa v \omega P` (`PeriodLemmas.FactorizableFunctions:13`): single-place multiplicative tensor-factor predicate $\forall h, y,\, h_v = 1 \implies P(h\,\iota_v(y)) = P(h)\,\omega(y)$, used in `T603 MatrixZetaIntegrals` and `T004 Proofs` to peel off unramified local zeta integrals one prime at a time. *Same* classical pure-tensor factorizability at place $v$.

**Main theorems.** *(Definition-only topic: `1` `def`, `0` `theorem`s.)* None in-topic; lemmas peeling local Euler factors from `Fa v \omega P` live in `T004 Proofs.PeriodLemmas.*` and `T603 MatrixZetaIntegrals`.

**Uses and used by.** Imports `T602 LocalSphericalIntegrals` (1 edge) and `T545 RankinSelbergIntegrals` (1). Imported by `T004 Proofs` (6 edges), `T661 HighlyRamifiedCharacters` (1), `T662 SatakeUniqueness` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T603`, `T360`, and `T004`.

---

### T689 `AutomorphicForms.GeneralLinear.HarishChandraFunction` (1 file, 16 lines, 3 declarations)

**What it builds.** Formulates existence of the Harish-Chandra spherical majorant function $\Xi : \mathrm{GL}_{m+1}(K) \to \mathbb{R}$ satisfying `HarishChandraFunctionProperties` at both archimedean places ($d = d_{\mathbb{K}} \in \{1, 2\}$ for $\mathbb{R}, \mathbb{C}$) and non-archimedean completions ($d = 1$ for $k_v$) (`ExistsArchimedeanHarishChandraXi`, `ExistsNonarchimedeanHarishChandraXi`), together with the local matrix-coefficient integrability criterion (`CuspFormCoefficientBoundedByXi`) showing that a Harish-Chandra $\Xi$-bound `XiB \Xi` on the diagonal matrix coefficient $h \mapsto \langle R_{j(h)}\psi, \psi\rangle_{\mu_0}$ implies `HasAlmostSquareIntegrableCoefficient j \psi` ($L^p(\mathrm{SL}_{m+1}(K))$ for all $p > 2$)!

**Main objects.**

- `GeneralLinearForms.HarishChandraFunction.{ExistsArchimedeanHarishChandraXi, ExistsNonarchimedeanHarishChandraXi, CuspFormCoefficientBoundedByXi}` (`HarishChandraFunction.Statement:10`--`:12`): the three local Harish-Chandra $\Xi$-function propositions consumed jointly by `T653 FiniteTemperedness` and `T656 GlobalArchimedeanVectors` / `T573 TemperedEverywhere`. *Same* classical Harish-Chandra spherical function $\Xi_G(g) = \int_K a(kg)^\rho\,dk$ and Cowling--Haagerup--Howe equivalence between $\Xi$-bounds and almost-$L^2$ matrix coefficients modulo center.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; all 3 `Prop` signatures are proved in `T004 Proofs.HarishChandraFunction.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.HarishChandraFunction.{ExistsArchimedeanHarishChandraXi, ExistsNonarchimedeanHarishChandraXi, CuspFormCoefficientBoundedByXi}` (`Statement:10`--`:12`): constructs $\Xi$ on $\mathrm{GL}_{m+1}(\mathbb{K})$ and $\mathrm{GL}_{m+1}(k_v)$ and deduces `HasAlmostSquareIntegrableCoefficient j \psi` from `XiB \Xi (fun h => ip (R_{j(h)}\psi) \psi)`.

**Uses and used by.** Imports `T573 TemperedEverywhere` (1 edge). Imported by `T004 Proofs` (5 edges) and `T573 TemperedEverywhere` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T573 TemperedEverywhere`, `T360 EveryPlace`, and `T004 Proofs`.

---

### T690 `AutomorphicForms.GeneralLinear.InducedParameters` (1 file, 16 lines, 1 declaration)

**What it builds.** Formulates the algebraic properties of the formal induced Satake-parameter system `ind K a : Sys F` along a finite number-field extension $K/F$ at any place $v \in \mathrm{Pl}(F)$ (`Statement`: `St_prj`), including the projection formula $\mathrm{ind}_K(a \otimes \mathrm{res}_K(\beta))(v) = \mathrm{ind}_K(a)(v) \otimes \beta(v)$ (whenever $0 \notin \beta(v)$), compatibility with real-shifted isobaric sums `IsobaricUniqueness.ev` and conjugation `cj`, locality on primes $w \mid v$, and degree bounds $n \le |\mathrm{ind}_K(a)(v)| \le [K:F]n$ with exact equality $|\mathrm{ind}_K(a)(v)| = [K:F]n$ whenever $v \nmid \mathrm{disc}(K)$!

**Main objects.**

- `GeneralLinearForms.InducedParameters.St_prj` (`InducedParameters.Statement:11`): the five-clause formal Satake projection-formula and degree proposition for `WhittakerExponentBound.ind K`. *Same* classical Frobenius-root induction $\prod_{w \mid v} \det(I - X^{f(w/v)} \mathrm{diag}(a_w))$ (roots are $f(w/v)$-th roots of $a_w$ weighted by inertia, giving $\sum_{w \mid v} f(w/v) n = [K:F]n$ whenever $e(w/v) = 1$, i.e.\ $v \nmid \mathrm{disc}(K)$).

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; proved in `T004 Proofs.InducedParameters.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.InducedParameters.St_prj` (`Statement:11`): establishes the formal projection formula, shift/conjugation compatibility, $w \mid v$ locality, and unramified degree $[K:F]n$ of `ind K a v`.

**Uses and used by.** Imports `T649 RankinSelbergFunctionalEquation` (1 edge) and `T510 Background` (1). Imported by `T004 Proofs` (3 edges), `T681 RationalPlaces` (1), `T682 TemperedProducts` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T682 TemperedProducts`, `T360 EveryPlace`, and `T004 Proofs`.

---

### T691 `AutomorphicForms.GeneralLinear.LogarithmicDerivatives` (1 file, 16 lines, 2 declarations)

**What it builds.** Defines the pole-subtracted negative logarithmic derivative `nl H u m s` and generalized Dirichlet-series representation predicate `Ser Q f F` on $\mathrm{Re}(s) > 1$ (`Defs`), consumed by `T636 PairGroupings.St_ser` and `T004 Proofs`.

**Main objects.**

- `GeneralLinearForms.LogDerivativeDefs.nl H u m s`, `Ser Q f F` (`LogarithmicDerivatives.Defs:12`, `:13`): $\mathrm{nl}(H, u, m, s) := \frac{m}{s - 1 - iu} - \frac{H'(s)}{H(s)}$ (which equals $-\frac{L'}{L}(s)$ when $H(s) = (s - 1 - iu)^m L(s)$!) and $\forall s \in \mathbb{C},\, \mathrm{Re}(s) > 1 \implies \sum_p f(p) Q(p)^{-s} = F(s)$. *Same* classical negative logarithmic derivative $-\frac{L'}{L}(s)$ written in terms of the regularized entire/nonvanishing completion $H(s)$.

**Main theorems.** *(Definition-only topic: `2` `def`s, `0` `theorem`s.)* None in-topic; analytic bounds and Dirichlet-series expansions of `nl` are stated in `T636 PairGroupings.St_ser` and proved in `T004 Proofs`.

**Uses and used by.** Imports `T510 Background` (1 edge), `T545 RankinSelbergIntegrals` (1), `T598 EulerProductPoles` (1). Imported by `T636 PairGroupings` (1 edge).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T636 PairGroupings`, `T360 EveryPlace`, and `T004 Proofs`.

---

### T695 `AutomorphicForms.GeneralLinear.ClosedFamilies` (1 file, 15 lines, 1 declaration)

**What it builds.** Formulates the countable-closure existence lemma (`Statement`: `ExistsClosedCountableFamily`) for an abstract `CuspFormTheory` $\Theta$: under `Θ.CuspClosureRules F` and `ProdOff \Theta S`, any countable set $A \subset \mathrm{Sys}(F)$ of cuspidal systems unramified outside $S$ embeds up to equality off $S$ into a `ClosedCuspFamily \Theta S` (a countable index set $C.B$ of cuspidal systems closed under contragredients, prime-order character twists, and every irreducible summand of pairwise tensor products!), enabling `T598 EulerProductPoles.ClosedFamilyHeightsConstant` and `T637 SatakeSystems.St_Hts` to run linear-independence and high-moment arguments inside a single countable closed tensor world.

**Main objects.**

- `GeneralLinearForms.ClosedFamilies.ExistsClosedCountableFamily` (`ClosedFamilies.Statement:11`): embeds any countable cuspidal family $A$ off $S$ into a `ClosedCuspFamily \Theta S`. *New* set-theoretic / algebraic closure gadget packaging countable tensor-twist-contragredient generation inside `CuspFormTheory`.

**Main theorems.** *(Statement-only topic: `0` `theorem` declarations in-topic; proved in `T004 Proofs.ClosedFamilies.*` and wired in `T360 EveryPlace.Assembly`.)*

- `GeneralLinearForms.ClosedFamilies.ExistsClosedCountableFamily` (`Statement:11`): given countable $A$ with $\forall x \in A,\, \Theta.\mathrm{Cusp}(S, x)$, `Θ.CuspClosureRules F`, and `ProdOff \Theta S`, produces $C : \mathrm{ClosedCuspFamily}(\Theta, S)$ covering $A$ off $S$.

**Uses and used by.** Imports `T608 PrimeOrderCharacters` (1 edge) and `T667 CharacterExtension` (1). Imported by `T521 EisensteinSums` (1 edge), `T004 Proofs` (1), `T662 SatakeUniqueness` (1).

**Results fed.** Its module lies in the import closure of 16+ `Results.*` theorems via `T521`, `T662`, `T360`, and `T004`.
