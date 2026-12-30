# T266: `AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine` --- Four-Quadrant Analytic Monodromy, Tsen Projectivity, Lang Semilinear Hodge--Tate Descent, Three-Cusp Symplectic Eigenspace Duality, and Local Equivalence for $\mathbb{P}^1 \setminus D$

*Walkthrough written by `Gemini 4 Carbon at high effort`.*

## 1. What the topic builds and why

`T266` (`AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine`, `133` files, `10,569` lines) constructs the **marked profinite and pro-$p$ etale fundamental groups of the punctured projective line $\mathbb{P}^1_K \setminus \{y_1, \dots, y_m, \infty\}$** over $\mathbb{C}$, arbitrary characteristic-$0$ fields $K$ of cardinality $\le \mathfrak{c}$, number fields, and $p$-adic fields $\mathbb{Q}_p$, and proves **both directions of the local $p$-adic genus-zero recognition and weight-$1$ three-cusp character theorems ($p \ne 2$)**.

`T266` is organized into two coupled namespaces:
1. **`AbsoluteGrothendieck.PuncturedLineGroup` (full profinite $\mathbb{P}^1_K \setminus D$, subfield descent, local profinite equivalence, and three-cusp weight-$1$ eigenspace duality):**
   - Proves without SGA 1 schemes or topological surface triangulations that for any characteristic-$0$ field $K$ with $|K| \le \mathfrak{c}$ and injective $y : \mathrm{Fin}\ m \to K$, the maximal Galois quotient $F$ of $\mathrm{Geo}(K, \Omega) = \mathrm{Gal}(\Omega / \overline{K}(X))$ unramified outside $\{y_1, \dots, y_m, \infty\}$ is **freely profinite of rank $m$** on cuspidal inertia generators (`line_freeness_holds` at `AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FreenessMarkingDescent:31`), carries the $(0, m + 1)$ Puiseux product-one surface marking (`markingTheorem_holds` at `:32`), commutes with base-field extensions $k \hookrightarrow K$ (`descentTheorem_holds₂` at `:33`), and sits inside a cyclotomically marked arithmetic extension $1 \to \widehat{F}_{m+2} \to E \to G_k \to 1$ (`lineGroupIsMarkedExtension_holds` at `:34`).
   - Proves for $p \ne 2$ the **bidirectional profinite genus-zero local equivalence** (`localTheoremEquivalence_holds` at `AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Main:34`), **three-cusp weight-$1$ eigenspace duality** (`eigenspace_duality_holds` and `lineWeightOneCharacters_holds` at `Main:38, 39`, via `character_or_inverse_in_weight_one` at `EigenspaceDuality.Main:12`), and the global density-one verification `puncturedRationalLineHypotheses_holds` (`Main:42`) showing that geometric punctured lines over number fields satisfy all hypotheses of `T445 DensityOnePlaces`!
2. **`AbsoluteGrothendieck.PuncturedLineInertia` (Tsen's $C_1$ theorem, central $p$-extension projectivity, Lang semilinear Hodge--Tate descent, and pro-$p$ genus-zero converse):**
   - Proves **Tsen's homogeneous solvability theorem** (`tsenTheorem_holds` at `AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TsenAndLineGroup:21`), vanishing of $H^2(\mathrm{Gal}(E/M), E^\times)$ on finite $p$-extensions, and **central $p$-extension projectivity** `LiftingStatement` (`Statement02:31`) of $\mathrm{Gal}(\overline{M}/M)$ for function fields $M / k(t)$ ($k = \overline{k}$, $\mathrm{char}\,k = 0$).
   - Proves **Lang-style semilinear isometric fixed-vector / Hodge--Tate descent** (`langFixedVectorBasis_holds` at `AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.GenusZeroConverse:12`, proved in `HodgeTateDescent.Main:45`), upgrading open-inertia Hodge--Tate homology on topologically finitely generated groups $F$ to full $G_1$-equivariant Hodge--Tate homology (`G_1 <=_o G_{Q_p}`), and deduces the split pro-$p$ genus-zero local recognition theorem (`localTheoremGenusZeroSplit_holds` at `GenusZeroConverse:14`)!

On the global route map (`out/MAP.md` Trunk D and `out/map/MAP_1.md`), `T266` imports `T306 MarkedLineExtensions`, `T311 ProfiniteSurfaceGroup`, `T354 GenusZeroGluing`, `T445 DensityOnePlaces`, and `T467 RiemannExistence`, and directly feeds `T003 Foundations.Curves`, `T410 CurveGroupPresentation`, `T408 ThricePuncturedLine`, and `T272 HodgeTateWeights` (`[SC 3/4, RL 12/12, Forms 6/6, ProP 11/14, Tower 14/21]`) toward `Results.Main.section_conjecture_theorem`.

---

## 2. The definitions

We inspect the exact Lean definitions in `PuncturedLine/Defs.lean`, `Statement.lean`, `Statement02.lean`, `LocalEquivalenceStatement.lean`, and `GenusZeroStatement.lean`.

- **`AbsoluteGrothendieck.PuncturedLineGroup.IsLargeCircleMonodromy`, `Grp`, `IsMarkedUnramifiedLineGroup`, and `IsMarkedLineQuotient`** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Defs:11, 24, 88, 96`):
  - `IsLargeCircleMonodromy rho x g` (`:11`) encodes analytic monodromy around $\infty \in \mathbb{P}^1(\mathbb{C})$ without path homotopy: for some radius threshold $T > 0$, four holomorphic $\mathbb{C}$-algebra section families `sL` ($\operatorname{Re} u < -T$), `sT` ($\operatorname{Im} u > T$), `sR` ($\operatorname{Re} u > T$), and `sB` ($\operatorname{Im} u < -T$) agree identically on the three corner quadrants $(\mathrm{NW}, \mathrm{NE}, \mathrm{SW})$ and are intertwined by $g \in G$ on the southeast corner $\{\operatorname{Re} u > T,\; \operatorname{Im} u < -T\}$!
  - `Grp K y pi` (`:24`) characterizes the geometric profinite fundamental group $F$ of $\mathbb{P}^1_{\overline{K}} \setminus \{y_1, \dots, y_m, \infty\}$ as a continuous surjection $\pi : \mathrm{Geo}(K, \Omega) \twoheadrightarrow F$ with kernel `FixesMaximalUnramifiedOutside K y` (`:22`: intersection of all open normal subgroups containing inertia outside $y \cup \{\infty\}$).
  - `IsMarkedUnramifiedLineGroup pr eps x y iota pi` (`:88`) equips an arithmetic extension $\mathrm{pr} : E \to G_k$ with a surjection $\pi : (\Omega \simeq_{\mathrm{alg}[k(X)]} \Omega) \twoheadrightarrow E$ of exact kernel `FixesMaximalUnramifiedOutside k y` sending $\varepsilon$-oriented Puiseux inertia (`Can`, `CanI`) at $y_0, \dots, y_{m+1}, \infty$ to $\ker(\mathrm{pr})$-conjugates of $x_0, \dots, x_{m+2}$ (`IsMarkedLineQuotient` at `:96` specializes to $k = \mathbb{Q}_p$).

- **`AbsoluteGrothendieck.PuncturedLineGroup.FreenessStatement`, `DescentTheorem`, and `LineGroupIsMarkedExtension`** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement:22, 36, 43`):
  - `FreenessStatement` (`:22`): for any characteristic-$0$ field $K$ with $|K| \le \mathfrak{c}$ and injective $y : \mathrm{Fin}\ m \to K$, any $\pi : \mathrm{Geo}(K, \Omega) \twoheadrightarrow F$ satisfying `Grp K y pi` is freely profinite (`FreeAll`) on $m$ inertia elements $\pi(\delta_0), \dots, \pi(\delta_{m-1})$ over $y_0, \dots, y_{m-1}$.
  - `DescentTheorem` (`:36`): for any characteristic-$0$ field extension $k \hookrightarrow K$ with $|K| \le \mathfrak{c}$ and $y : \mathrm{Fin}\ m \hookrightarrow k$, there exists a field embedding $J : \Omega \hookrightarrow \Omega'$ ($J(X) = X$) and continuous Galois restriction $\mathrm{res} : \mathrm{Aut}_{K(X)}(\Omega') \to \mathrm{Aut}_{k(X)}(\Omega)$ respecting geometric subgroups, inertia, and `FixesMaximalUnramifiedOutside` (`IsRestrictionAlongEmbedding` at `Defs:47`, `RestrictionRespectsInertia` at `Defs:54`).
  - `LineGroupIsMarkedExtension` (`:43`): constructs the compact totally disconnected arithmetic extension $1 \to \ker(\mathrm{pr}) \to E \xrightarrow{\mathrm{pr}} G_k \to 1$ satisfying `IsMarkedUnramifiedLineGroup`, `Pre0`, and `IsCyclotomicMarking`.
  - *Comparison & precision flag:* Notice the explicit cardinality hypothesis `Cardinal.mk K <= Cardinal.continuum` ($|K| \le \mathfrak{c}$) on `FreenessStatement`, `DescentTheorem`, and `LineGroupIsMarkedExtension`! Why is $|K| \le \mathfrak{c}$ present? Because `T266` proves freeness of $\pi_1^{\mathrm{et}}(\mathbb{P}^1_K \setminus D)$ by descending finite covers to a finitely generated subfield $k_0 \subset K$, embedding $\overline{k_0} \hookrightarrow \mathbb{C}$ (`embedding_into_complex` at `Counting/Homomorphisms:38`), and transferring the complex four-quadrant monodromy generators back to $K$ via `DescentTheorem`! (Every field used in `AnabelianGeometry` over $\mathbb{Q}$, $\mathbb{Q}_p$, or $\mathbb{C}_p$ has cardinality $\le \mathfrak{c}$.)

- **`AbsoluteGrothendieck.PuncturedLineInertia.TsenTheorem`, `LiftingStatement`, and `LangStatement`** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement02:11, 31, 104`):
  - `TsenTheorem` (`:11`): for algebraically closed characteristic-$0$ $k$, finite $M / k(t)$, and $|\iota|$ homogeneous degree-$e > 0$ polynomials in $|\sigma|$ variables over $M$ with $e |\iota| < |\sigma|$, there exists $0 \ne x \in M^\sigma$ vanishing on all $f_i$.
  - `LiftingStatement` (`:31`): for every finite $M / k(t)$ as above, $\mathrm{Gal}(\overline{M}/M)$ (`GaM M`) satisfies central order-$p$ $p$-group projectivity `Proj p` (`:28`: every locally constant homomorphism into $Q$ lifts across any central order-$p$ kernel extension $1 \to \mathbb{Z}/p\mathbb{Z} \to P \twoheadrightarrow Q \to 1$ of finite $p$-groups).
  - `LangStatement p` (`:104`): upgrades open-inertia Hodge--Tate decomposition on $C_{\mathrm{hom}}(V, \mathbb{C}_p)$ ($V \le_o F$, $F$ topologically finitely generated) to $G_1$-equivariant Hodge--Tate eigen-homomorphisms (`G_1 <=_o G_{Q_p}`).

---

## 3. The main theorems

- **Theorem 3.1 (Freeness, $(0, m+1)$ Puiseux marking, base-field descent, and arithmetic marked extension for $\mathbb{P}^1_K \setminus D$ --- `line_freeness_holds`, `markingTheorem_holds`, `descentTheorem_holds₂`, and `lineGroupIsMarkedExtension_holds`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FreenessMarkingDescent:31, 32, 33, 34`).**
  `FreenessStatement`, `MarkingTheorem`, `DescentTheorem`, and `LineGroupIsMarkedExtension` all hold unconditionally.

- **Theorem 3.2 (Tsen's theorem, Lang semilinear Hodge--Tate descent, and split pro-$p$ genus-zero local recognition --- `tsenTheorem_holds` at `AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TsenAndLineGroup:21`; `langFixedVectorBasis_holds` and `localTheoremGenusZeroSplit_holds` at `GenusZeroConverse:12, 14`).**
  `TsenTheorem`, `LangStatement p`, and `LocalTheoremGenusZeroSplit p` hold unconditionally for every prime $p$.

- **Theorem 3.3 (Three-cusp symplectic eigenspace duality, bidirectional profinite local equivalence, and global density-one line package --- `localTheoremEquivalence_holds`, `eigenspace_duality_holds`, `lineWeightOneCharacters_holds`, and `puncturedRationalLineHypotheses_holds`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Main:34, 38, 39, 42`).**
  `LocalTheoremEquivalence p`, `Dual_Cut p`, `LineWeightOneCharacters p`, and `PuncturedRationalLineHypotheses` hold unconditionally.

---

## 4. The proofs, worked through

### 4.1 Four-quadrant analytic monodromy and subfield descent (`FreenessMarkingDescent.lean:17`--`35`)

1. **Analytic generators over $\mathbb{C}$ (`largeCircleInertiaAtInfinity_holds` at `:19`, `analyticGenerators_holds` at `:20`, `complexGeneratorTuple_holds` at `:21`):** Separating finite punctures $a_1, \dots, a_m \in \mathbb{C}$ by vertical/horizontal strips and enclosing them inside the four half-planes $\{\operatorname{Re} u < -T\}$, $\{\operatorname{Im} u > T\}$, $\{\operatorname{Re} u > T\}$, $\{\operatorname{Im} u < -T\}$, any finite Galois extension $L / \mathbb{C}(X)$ unramified outside $\{a_1, \dots, a_m, \infty\}$ splits into holomorphic sections on simply connected half-planes (`AnalyticContinuation/Gluing.lean`). Comparing quadrant overlaps expresses the large-circle monodromy at $\infty$ (`IsLargeCircleMonodromy`, identified with algebraic inertia at $1/X = 0$ by `In.in_inertiaAtInfty`) as the ordered product $g_1 \cdots g_m$ of local inertia loops around $a_1, \dots, a_m$, while Hurwitz braid moves (`hurwitz_moves_holds` at `:17`) reorder punctures freely.
2. **Surjectivity onto finite $m$-generated groups via Riemann Existence + Gaschuetz/homomorphism counting (`complexQuotients_holds` at `:22`, `homomorphism_count_holds` at `:28`, `line_freeness_holds` at `:31`):** `RiemannExistenceFunctionRing.riemannExistenceForLine_holds` (`T467`) realizes every $m$-generated finite quotient $G$ as an unramified Galois cover over $\mathbb{C}$ (`Quo C y`). For an arbitrary characteristic-$0$ field $K$ with $|K| \le \mathfrak{c}$, descending each finite cover to a finitely generated subfield (`cover_descent_holds` at `:23`), embedding into $\mathbb{C}$ (`complex_embedding_holds` at `:24`), and transferring back via `line_restriction_holds` (`:25`) establishes both `m`-generator generation and surjectivity onto every $m$-generated finite group $G$. Since a topologically $m$-generated profinite group mapping onto $\widehat{F}_m$'s finite quotients has matching finite-homomorphism counts (`homomorphism_count` at `Counting/Homomorphisms:6`), the map $\widehat{F}_m \to F$ is an isomorphism (`line_freeness_holds`)!

### 4.2 Closed-subspace proof of Lang semilinear Hodge--Tate descent (`HodgeTateDescent/Main.lean:10`--`56`)

Look at `hodgeTate_descent_single_weight` (`HodgeTateDescent/Main:10`--`43`):
1. Because $F$ is topologically finitely generated (`hfg`) and $V \le_o F$ is open, the $\mathbb{C}_p$-vector space $\mathrm{Hom}_{\mathrm{cont}}(V, \mathbb{C}_p)$ (`ContinuousPadicComplexHoms p V`) is **finite-dimensional over $\mathbb{C}_p$** (`finiteDimensional_continuousHom_of_isOpen` at `:21`)!
2. Therefore, the $\mathbb{C}_p$-span $S'$ of all $G_1$-equivariant integer-weight cyclotomic eigen-homomorphisms inside the Banach space $C(V, \mathbb{C}_p)$ is a finite-dimensional subspace of a normed space over the complete field $\mathbb{C}_p$, hence **topologically closed** (`S'.closed_of_finiteDimensional` at `:28`)!
3. Given an *inertia*-equivariant weight-$k$ homomorphism $\psi : V \to \mathbb{C}_p$ (`H <=_o I_{Q_p}`), twisted Galois/Frobenius averaging (`exists_open_subgroup_eigenvector_norm_sub_le₂` at `:36`, proved in `AveragingStep.lean` and `EigenvectorApproximation.lean` via trace-one elements over finite unramified/ramified steps) constructs for every $\varepsilon > 0$ a full open-$G_1$-subgroup weight-$k$ eigen-homomorphism $\varphi'$ with $\|\psi - \varphi'\|_\infty \le \varepsilon / 2 < \varepsilon$! Thus $\psi \in \overline{S'} = S'$, proving `puncturedLineGroup_langFixedVectorBasis` (`:45`)!

### 4.3 Heisenberg/symplectic eigenspace duality on weight-$1$ characters (`EigenspaceDuality/Main.lean:12`--`101`)

Why must **either $\lambda$ or $\lambda^{-1}$** occur in Hodge--Tate weight $1$ for every cuspidal finite-level character $\lambda$ (`character_or_inverse_in_weight_one` at `EigenspaceDuality/Main:12`, $p \ne 2$)?
1. On an open normal subgroup $U \trianglelefteq \ker \pi$ with `{0, 1}` Hodge--Tate decomposition (`hW`) and cuspidal central/Heisenberg commutator pairing, `EigenspaceDuality/Form.lean` constructs a non-degenerate $\mathbb{C}_p$-valued alternating pairing `cuspidalSymplecticForm` (`cuspidalSymplecticForm_nondegenerate` at `Form:64`) on cusp-vanishing continuous additive maps $U \to \mathbb{C}_p$ that transforms under $\Gamma \le_o G_{\mathbb{Q}_p}$ by the **first power of the cyclotomic character $\chi_{\mathrm{cyc}, p}$** (`heisenberg_form_map_eq_mul_of_permutes_cusps` at `FormMultiplier:10`)!
2. Consequently (`cuspidalSymplecticForm_weight_zero_eq_zero` at `AdditiveMaps:86`), the weight-$0$ subspace is **isotropic** for `cuspidalSymplecticForm`: two weight-$0$ vectors pair to weight $0 + 0 = 0$, whereas the symplectic form carries weight $1$, forcing their pairing to vanish!
3. Given a nonzero cusp-vanishing $\lambda$-eigenvector $v$, non-degeneracy of `cuspidalSymplecticForm` pairs $v$ non-trivially with a $\lambda^{-1}$-eigenvector $v^*$ (`eigenspaceProjection` in `EigenspaceProjection.lean`). Because $\{0, 1\}$ spans the entire space and $(\text{weight } 0) \perp (\text{weight } 0)$, $v$ and $v^*$ **cannot both have pure weight $0$** (`eigenspace_duality_of_cuspidal_eigenvector` at `Duality:22`) --- so either the $\lambda$-eigenspace or the $\lambda^{-1}$-eigenspace has a nonzero weight-$1$ projection!

---

## 5. What we learn

- **Isotropy of weight $0$ under a weight-$1$ symplectic commutator form forces $\lambda$ or $\lambda^{-1}$ into weight $1$ (`EigenspaceDuality/Form.lean`, `Duality.lean`):** On a punctured genus-$0$ curve cover (unlike a closed curve where Poincare duality pairs $H^1$ directly), cusp-vanishing cohomology carries a non-degenerate weight-$1$ alternating pairing from Heisenberg/commutator relations; because $0 + 0 \ne 1$, weight-$0$ cannot contain both $\lambda$ and $\lambda^{-1}$, guaranteeing enough weight-$1$ logarithmic eigenforms to drive `T445 DensityOnePlaces`!
- **Closedness of finite-dimensional subspaces in $C(V, \mathbb{C}_p)$ turns $\varepsilon$-approximate Lang-Hilbert-90 eigenvectors into exact $G_1$-bases (`HodgeTateDescent/Main.lean:28`--`42`):** No infinite matrix product or Newton iteration is needed once $\dim_{\mathbb{C}_p} \mathrm{Hom}_{\mathrm{cont}}(V, \mathbb{C}_p) < \infty$ makes the $G_1$-eigen-span closed in $C(V, \mathbb{C}_p)$.

---

## 6. Human sources

- Chiungtze C. Tsen, *Divisionalgebren ueber Funktionenkoerpern*, Nachr. Ges. Wiss. Goettingen Math.-Phys. Kl. (1933), 335--339 (Tsen's $C_1$ theorem for homogeneous systems over one-variable function fields over algebraically closed fields).
- Jean-Pierre Serre, *Galois Cohomology*, Springer Monographs in Mathematics, Springer, Berlin, 1997, Ch. I--II ($H^2 = 1$, cohomological dimension $\le 1$, and central $p$-group embedding projectivity).
- Shankar Sen, *Lie algebras of Galois groups arising from Hodge--Tate modules*, Ann. of Math. (2) **97** (1973), 160--170, and John T. Tate, *$p$-divisible groups*, in *Proc. Conf. Local Fields (Driebergen, 1966)*, Springer, 1967, 158--183 (semilinear $\mathbb{C}_p$-descent from inertia to open subgroups of $G_{\mathbb{Q}_p}$).
- Alexander Grothendieck, *Revetements etales et groupe fondamental (SGA 1)*, Lecture Notes in Math. **224**, Springer, 1971, Expose X & XIII (free profinite presentation and base-change invariance of $\pi_1^{\mathrm{et}}(\mathbb{P}^1_K \setminus D)$ in characteristic $0$).
- *Unfound constructions after literature search:* The four-half-plane section-gluing formulation `IsLargeCircleMonodromy` of algebraic inertia at $\infty$ and the weight-$1$ cuspidal-Heisenberg symplectic duality proof `character_or_inverse_in_weight_one` for punctured-line covers: none found (searched: `"four half-planes" "monodromy at infinity" "etale fundamental group"`, `"Hodge-Tate weight 1" "symplectic" "character or inverse" "punctured line"`).

---
