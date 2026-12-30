# T416: `AnabelianGeometry.Foundations.ModuliSpaces` --- Scheme-Free Moduli Coordinates via Canonical Weierstrass Pole-Number Bases, Chow-Form Marking Codes, Finite $l$-Group Hurwitz Orbit Euler Products, Frattini Level Kernels, and Ultraproduct Curve Limits

*Walkthrough written by `Gemini 4 Carbon at high effort`.*

## 1. What the topic builds and why

`T416` (`AnabelianGeometry.Foundations.ModuliSpaces`, `54` files, `3,053` lines) constructs the **moduli, Hurwitz-stack, definable-family, and ultraproduct-limit machinery for $n$-pointed genus-$g$ curves without schemes or Deligne--Mumford stacks $\mathcal{M}_{g, n}$**.

Why does `AnabelianGeometry` need a scheme-free substitute for $\mathcal{M}_{g, n}$ and finite Hurwitz stacks on the route to `Results.Main.section_conjecture_theorem`?
In positive-characteristic and mixed-characteristic anabelian reconstruction over global function fields and ultraproducts (`T155`, `T030`, `T303`, feeding `ProPGrothendieckConjecture` and `SectionConjecture`), one must:
1. parameterize pointed genus-$g$ curves $(L, S_0, \dots, S_n)$ by finite tuples of field scalars so that sequences of curves over varying residue fields $\overline{\mathbb{F}}_{p_i}$ or $\overline{\mathbb{F}}_p$ can be glued into **ultrapower/ultraproduct limit curves** (`ModCC7C.limit_curves_canonical_bases`) and cut out by first-order / polynomial conditions (`DefinableFamilies/*`);
2. pass a non-rigid curve ($n < 2g + 2$) into the rigid range ($n' \ge 2g + 3$) by adjoining unordered finite zero-loci of $(2g + 3)$-tuples of extra places and encoding those finite sets Galois-equivariantly via **multivariate linear Chow-form coefficients** (`AdditionalMarkingTuples.chowFormCoeff`, `IsChowFormCode`) so global curves with prescribed local pro-$l$ tower reductions can be reconstructed (`ExistsCurveWithGoodReductions`); and
3. count Frobenius orbits on finite $l$-group tame Hurwitz cover sets (`HurwitzSet`, `IsHurwitzOrbitEulerProduct`) and bound pro-$l$ Frattini level quotients by tame level kernels (`LevelQuotientKernel`, `levelQuotientKernelLe_holds`).

`T416` accomplishes all three tasks across six subdirectories (`LabelledCurves`, `AdditionalMarkings`, `DefinableFamilies`, `FrobeniusMatching`, `LimitsOfCurves`, `TowerGroups`):
- **Canonical Weierstrass pole-number bases (`LabelledCurves/CanonicalBasis.lean`, `PoleNumbers.lean`):** When $n \ge 2g + 2$, an $(n + 1)$-pointed genus-$g$ function field $(X.L, S_0, \dots, S_n)$ is uniquely represented by a sequence $(x_j)_{j \in \mathbb{N}} \subset X.L$ of functions with exact pole order $j$ at $S_0$ (or $0$ at the $g$ Weierstrass gaps), normalized by Gaussian elimination at $S_1, \dots, S_n$ for $j \le 2g + 1$ and by lexicographically minimal products $x_j = x_a x_{j - a}$ for $j \ge 2g + 2$ (`exists_add_of_two_poleNumbers` at `AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.PoleNumbers:100`), reducing the entire curve and its markings to a finite structure-constant vector $y : \mathrm{CanonicalBasisIndex}\ g\ n \to k$ (`Cu.IsCanonicalBasis` at `AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.CanonicalBasis:9`).
- **Chow-form codes for added markings (`AdditionalMarkings/Defs.lean`):** Encodes finite polynomial-cut sets `TT X g L` of $(2g + 3)$-tuples of added places via the coefficients of $\prod_{a=1}^N (X_{\mathrm{none}} - \sum_i y_{a, i} X_{\mathrm{some}\,i})$ (`chowFormCoeff` at `:31`, `IsChowFormCode` at `:34`).
- **Hurwitz cover sets, weighted Frobenius orbit Euler products, and definable cover-class spaces (`LabelledCurves/Defs.lean`, `DefinableFamilies/*`):** Defines finite $l$-group Hurwitz sets `HurwitzSet` (`LabelledCurves/Defs:46`), weighted Frobenius orbit generating series `IsHurwitzOrbitEulerProduct` (`:55`), and `LevelQuotientKernel` (`DefinableFamilies/LevelKernel:13`).
- **Compactness of inseparable algebraic-closure automorphisms, Frattini kernel comparison, ultraproduct curve limits, and constant-field Frobenius divisibility (`FrobeniusMatching/LevelKernel.lean`, `LimitsOfCurves/CanonicalBases.lean`, `TowerGroups/ConstantField.lean`, `DefinableFamilies/OpenSubgroupFixedField.lean`).**

On the global route map (`out/MAP.md` Trunk D and `out/map/MAP_1.md`), `T416` imports `T003 Curves` and `T241 Families`, and feeds `T003`, `T030 FundamentalGroups`, `T303 Assembly`, and `T100 GaloisRepresentations` (`[SC 3/4, RL 8/12, ProP 5/14, Tower 14/21]`) toward `Results.Main.section_conjecture_theorem`.

---

## 2. The definitions

We inspect the exact Lean definitions in `LabelledCurves/Defs.lean`, `CanonicalBasis.lean`, `AdditionalMarkings/Defs.lean`, and `DefinableFamilies/LevelKernel.lean`.

- **`PadicSections.G.LabelledCurveModuli.Cu`, `TestDatum`, `HurwitzSet`, and `IsHurwitzOrbitEulerProduct`** (`AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.Defs:12, 31, 46, 55`):
  - `Cu k n` (`:12`) packages a function field `L / k`, an overfield `A / L` (with relative automorphism group `Cu.G`, defined at `:19` as the $X.L$-algebra automorphism group $\mathrm{Aut}_{X.L}(X.A)$), and $n$ marked places `S : Fin n -> HPlace k L`. For a place $V$, `X.Can m zeta V` (`:28`) is the set of inertia automorphisms $\sigma \in X.G$ fixing a valuation ring $W \mid V$ and scaling every $m$-th root $y^m = t$ of every uniformizer $t$ of $V$ by $\zeta \in k$.
  - `TestDatum l n` (`:31`) packages a finite $l$-group $\Gamma$ (`IsPGroup l Gamma`), target local inertia subsets $C : \mathrm{Fin}\ n \oplus \mathrm{Fin}\ r \to \mathcal{P}(\Gamma)$ at $n$ fixed + $r$ movable branch places, a symmetry subgroup $H \le \mathrm{MulAut}(\Gamma) \times S_r$ containing all inner automorphisms $(\mathrm{conj}_\gamma, 1)$, and a character $\mathrm{ch} : H \to \mathrm{Multiplicative}(\mathbb{Z}/l^b\mathbb{Z})$ trivial on inner automorphisms.
  - `HurwitzSet X tau zeta` (`:46`) is the set of pairs $(m_1, m_2)$ where $m_1 : \mathrm{Fin}\ r \to \mathrm{HPlace}\ k\ X.L$ adjoins $r$ distinct unlabelled places disjoint from $X.S$, and $m_2 : X.G \twoheadrightarrow \Gamma$ has open kernel, kills tame unit inertia `X.Can 1 1 V` at all places outside $X.S \cup m_1$, and maps `X.Can (l^b) zeta` onto $C_i$ at every marked/added place.
  - `IsHurwitzOrbitEulerProduct X tau zeta omega phi z` (`:55`) states that the formal power series $z \in k[[T]]$ equals `weightedOrbitZeta fr (fun y => omega^(ch (w y)))` for the permutation `fr` induced by a Frobenius endomorphism $\varphi : X.A \simeq_{+*} X.A$ on a transversal $Y$ of $H$-orbits on `HurwitzSet`. Comparison: *variant* of the finite-level Hurwitz stack fiber over $\mathcal{M}_{g, n}$ and its twisted Lefschetz/Frobenius fixed-point zeta series, formulated directly on $\mathrm{Aut}_{X.L}(X.A)$.

- **`PadicSections.G.LabelledCurveModuli.Cu.IsCanonicalBasis`** (`AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.CanonicalBasis:9`):
  - For $X : \mathrm{Cu}\ k\ (n + 1)$, genus $g$, sequence $x : \mathbb{N} \to X.L$, and coordinate vector $y : \mathrm{CanonicalBasisIndex}\ g\ n \to k$ where $\mathrm{CanonicalBasisIndex}\ g\ n = (\mathrm{Fin}(3g+2)^2 \times \mathrm{Fin}(6g+3)) \oplus (\mathrm{Fin}(3g+2) \times \mathrm{Fin}\ n)$ (`:8`), asserts five clauses:
    1. for every $j \in \mathbb{N}$, either `PoleEx (X.S 0) j (x j)` ($x_j \in L(j S_0) \setminus L((j-1) S_0)$) or ($x_j = 0$ and no $f \in X.L$ has exact pole order $j$ at $S_0$);
    2. for $j \le 2g + 1$ with $x_j \ne 0$, there exists a pivot $i \in \mathrm{Fin}\ n$ with $x_j(S_{i+1}) = 1$, $x_j(S_{i'+1}) = 0$ for all $i' < i$, and $x_{j'}(S_{i+1}) = 0$ for all $j < j' \le 2g + 1$ (reduced row-echelon normalization across $S_1, \dots, S_n$!);
    3. for every $j \ge 2g + 2$, $x_j = x_a \cdot x_{j - a}$ for the smallest $1 \le a < j$ with $x_a x_{j - a} \ne 0$;
    4. for $i, j < 3g + 2$, $x_i x_j = \sum_{a < 6g + 3} y_{\mathrm{inl}(i, j, a)} x_a$ (with $y_{\mathrm{inl}(i, j, a)} = 0$ whenever $x_a = 0$);
    5. for $j < 3g + 2$ and $i < n$, $x_j(S_{i+1}) = y_{\mathrm{inr}(j, i)}$.
  - *Comparison & precision flag:* This is a *new* birational coordinate chart for pointed curves in the rigid regime $n \ge 2g + 2$: because $L((2g+1) S_0)$ embeds injectively into $k^n$ by evaluation at $S_1, \dots, S_n$ (`ModCC1A.inj` at `PoleNumbers:40`), reduced row-echelon form at $(S_1, \dots, S_n)$ eliminates all continuous gauge freedom in choosing Weierstrass pole functions at $S_0$, turning isomorphism classes of $(n+1)$-pointed genus-$g$ curves into explicit algebraic relations on $y$!

- **`PadicSections.G.AdditionalMarkingTuples.chowFormCoeff`, `IsChowFormCode`, and `ExistsCurveWithGoodReductions`** (`AnabelianGeometry.Foundations.ModuliSpaces.AdditionalMarkings.Defs:31, 34, 41`):
  - `chowFormCoeff y m` (`:31`) extracts the $m$-monomial coefficient of the homogeneous product $\prod_{a \in \mathrm{Fin}\ N} \bigl(X_{\mathrm{none}} - \sum_{i \in \iota} y_{a, i} X_{\mathrm{some}\,i}\bigr)$, encoding an unordered $N$-tuple of vectors $\{y_a\}_{a < N} \subset k^\iota$ up to $S_N$-permutation; `IsChowFormCode` (`:34`) applies `chowFormCoeff` to the canonical-basis coordinate vectors of all $N$ added $(2g + 3)$-tuples in `TT X g L` (`:29`).
  - `ExistsCurveWithGoodReductions B X l g` (`:41`) states the existence of a global $n$-pointed genus-$g$ hyperbolic curve $Y$ over $\overline{K}$ with $G_K$-compatible place permutations whose pro-$l$ tower (`twT`) admits good valuation reductions (`IsGoodTowerReduction`) outside the bad locus $B.S_0$ isomorphic to the prescribed local pointed curves $(X_v)_{v \notin B.S_0}$.

- **`PadicSections.G.FixedPointSeriesCongruence.LevelQuotientKernel`** (`AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.LevelKernel:13`):
  - Defines $\mathrm{LevelQuotientKernel}(X, l, D, j) := \overline{\langle\langle \bigcup_{V \notin D} X.\mathrm{Can}(1, 1, V) \rangle\rangle_{X.G} \cdot \Phi_j^{(l)}(X.G)}$, the closed normal subgroup of $X.G$ generated by inertia outside $D$ and the $j$-th $l$-Frattini subgroup `frattiniSeries₂` of $(X.G, l, j)$.

---

## 3. The main theorems

- **Theorem 3.1 (Pole-number spanning and additive decomposition for $j \ge 2g + 2$ --- `PadicSections.G.ModCC1A.span_of` and `exists_add_of_two_poleNumbers`, `AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.PoleNumbers:71, 100`).**
  Over an algebraically closed field $k$, for any genus-$g$ function field $F/k$ and place $c$:
  1. (`span_of`, `:71`): Any sequence $(x_j)_{j \in \mathbb{N}}$ choosing an exact pole-order-$j$ function at $c$ for each pole number $j$ (and $0$ at gaps) spans $L((N - 1) c)$ over $k$ for every $N \in \mathbb{N}$ via $\{x_j : j < N\}$.
  2. (`exists_add_of_two_poleNumbers`, `:100`): Every integer $j \ge 2g + 2$ decomposes as $j = a + (j - a)$ with $1 \le a < j$ such that both $a$ and $j - a$ are pole numbers at $c$.

- **Theorem 3.2 (Ultrapower/ultraproduct convergence of curves with canonical bases --- `PadicSections.G.ModCC7C.limit_curves_canonical_bases`, `AnabelianGeometry.Foundations.ModuliSpaces.LimitsOfCurves.CanonicalBases:11`).**
  `LabelledCurveModuli.C7` holds: along any non-principal ultrafilter $\mathcal{U}$ on $\mathbb{N}$, a sequence of $(n + 1)$-pointed genus-$g$ curves ($n \ge 2g + 2$) equipped with canonical bases $(x_i, y_i)$ (`IsCanonicalBasis`) converges in the ultraproduct function field `UP U` to a hyperbolic $(n + 1)$-pointed genus-$g$ curve carrying the ultralimit canonical basis.

- **Theorem 3.3 (Compactness of algebraic-closure automorphism groups, $l$-Frattini level-kernel bound, separable fixed-field finiteness, and constant-field Frobenius divisibility --- `levelQuotientKernelLe_cpt` and `levelQuotientKernelLe_holds` at `AnabelianGeometry.Foundations.ModuliSpaces.FrobeniusMatching.LevelKernel:9, 163`; `finiteDimensional_fixedField_inf_separableClosure` at `DefinableFamilies.OpenSubgroupFixedField:54`; `openSubgroupActsOnConstants_holds` at `TowerGroups.ConstantField:12`).**
  1. (`levelQuotientKernelLe_cpt`, `:9`, and `levelQuotientKernelLe_holds`, `:163`): For any algebraic closure $A / L$ (even inseparable!), $\mathrm{Aut}_L(A)$ ($A \simeq_{\mathrm{alg}[L]} A$) is compact in the Krull topology, and for any continuous surjection $\mathrm{rs} : (A \simeq_{\mathrm{alg}[L]} A) \twoheadrightarrow D$ onto a pro-$l$ tower quotient unramified outside $X.S$, $\mathrm{rs}^{-1}(\Phi_j^{(l)}(D)) \le \mathrm{LevelQuotientKernel}(X, l, \operatorname{im} X.S, j)$.
  2. (`finiteDimensional_fixedField_inf_separableClosure`, `:54`): For every open subgroup $U \le (A \simeq_{\mathrm{alg}[L]} A)$, $\mathrm{fixedField}(U) \cap L^{\mathrm{sep}}$ is finite-dimensional over $L$.
  3. (`openSubgroupActsOnConstants_holds`, `:12`): For any function field $K$ over a finite field $k_a$ of characteristic $p$ and any open subgroup $H \le G_K$, there exists a minimal $d_{\min} \ge 1$ realized by an element of $H$ acting as $x \mapsto x^{p^{d_{\min}}}$ on $\overline{\mathbb{F}}_p \subset \overline{K}$, and every constant-field Frobenius power realized on $H$ is fixed by $x \mapsto x^{p^{d_{\min}}}$.

---

## 4. The proofs, worked through

### 4.1 Pigeonhole proof of Weierstrass pole-number sum decomposition (`PoleNumbers.lean:40`--`139`)

- **Evaluation injectivity (`inj` at `:40`--`65`):** If $f \in L(m S_0)$ vanishes at $n$ distinct places $S_1, \dots, S_n$ with $m + 1 \le n$, then $f \in L\bigl(m S_0 - \sum_{i=1}^n S_i\bigr)$; since $\deg\bigl(m S_0 - \sum_{i=1}^n S_i\bigr) = m - n < 0$, $L(D) = \{0\}$ gives $f = 0$.
- **Inductive Riemann--Roch spanning (`span_of` at `:71`--`98`):** By induction on $N$: if $f \in L(N c) \setminus L((N-1) c)$, then $N$ is a pole number (`PoleEx c N f`), so $x_N$ also has exact pole order $N$ at $c$; subtracting the leading Laurent scalar multiple $a x_N$ (`lead` at `:91`) drops $f - a x_N$ into $L((N-1) c)$, where the induction hypothesis applies.
- **Two-pole-number sum for $j \ge 2g + 2$ (`exists_add_of_two_poleNumbers` at `:100`--`139`):** By Riemann--Roch (`PoleNumberCount.card_filter_isPoleNumber` and `isPoleNumber_of_two_mul_genus_le`), every non-pole number (Weierstrass gap) at $c$ lies in $\{0, \dots, 2g\}$ and the gap set $G$ has exact cardinality $|G| = g$ (`hGc` at `:104`). Suppose for contradiction that no $a \in \{1, \dots, j - 1\}$ has both $a$ and $j - a$ pole numbers. Then $\{1, \dots, j - 1\} \subseteq A_1 \cup A_2$, where $A_1 = \{1 \le a < j : a \in G\}$ and $A_2 = \{1 \le a < j : j - a \in G\}$ (`hsub` at `:120`). Since $A_1 \subseteq G$ has $|A_1| \le g$ and $a \mapsto j - a$ injects $A_2$ into $G$ so $|A_2| \le g$ (`hA2` at `:127`), we get $j - 1 \le |A_1| + |A_2| \le 2g$, contradicting $j \ge 2g + 2$!

### 4.2 Ultrafilter limit of canonical bases (`LimitsOfCurves/CanonicalBases.lean:11`--`83`)

Given a sequence of curves $X_{\mathrm{ix}(i)}$ in a family $F$ ($n \ge 2g + 2$) with canonical bases $(x_i, y_i)$ and a non-principal ultrafilter $\mathcal{U}$ on $\mathbb{N}$:
1. `ModCC7B.rep` (`:16`) lifts each bounded-pole sequence $(x_{i, j})_{i \in \mathbb{N}}$ in the ultraproduct function field `UP U` into the limit curve subfield $D.\mathrm{Sf}$, producing candidate basis elements $\mathrm{xs}_j$, while `ModCC7A.curve D` (`:19`) establishes that $D.\mathrm{Sf}$ is a genus-$g$ function field with $n + 1$ distinct limit places (`hinj` at `:21`, Euler characteristic $2g - 2 + (n + 1) > 0$ at `:31`).
2. To pass the **existential discrete choices** in `IsCanonicalBasis` through the ultraproduct:
   - For $j \le 2g + 1$ with $\mathrm{xs}_j \ne 0$ (`:35`--`51`), $\mathcal{U}$-almost all $i$ have $x_{i, j} \ne 0$, hence a pivot index $a_i \in \mathrm{Fin}\ n$; since $\mathrm{Fin}\ n$ is **finite**, the ultrafilter pigeonhole lemma `ModCC7B.ae_fin` (`:43`) selects a *single* $a \in \mathrm{Fin}\ n$ valid for $\mathcal{U}$-almost all $i$, transferring `ValAt = 1` and triangular zeroes via `ModCC7A.valAt_iff`!
   - Likewise, for $j \ge 2g + 2$ (`:52`--`66`), the minimal decomposition index $a_i \in \mathrm{Fin}\ j$ lies in the **finite** type $\mathrm{Fin}\ j$, so `ModCC7B.ae_fin` (`:58`) stabilizes $a$ $\mathcal{U}$-almost everywhere, preserving $\mathrm{xs}_j = \mathrm{xs}_a \cdot \mathrm{xs}_{j - a}$ and minimality!
   - Finally (`:67`--`80`), the finite sum $x_i x_j = \sum_{a < 6g+3} y_{\mathrm{inl}(i, j, a)} x_a$ and point evaluations `ValAt` pass directly across `UltralimitFunctionField.mk U`.

### 4.3 Perfect-closure compactness and Frattini level-kernel comparison (`FrobeniusMatching/LevelKernel.lean:9`--`170`)

- **Compactness without separability (`levelQuotientKernelLe_cpt` at `:9`--`49`):** In characteristic $p > 0$, an algebraic closure $A / L$ is *not* Galois over $L$ when $L$ is imperfect, so Mathlib's `IsGalois.krullTopology` compactness does not directly apply to $\mathrm{Aut}_L(A)$. Instead, `levelQuotientKernelLe_cpt` passes to the **perfect closure** $P = \mathrm{perfectClosure}(L, A) \subset A$ (`:11`): because $P$ has unique purely inseparable $p^k$-th roots in $A$, `Subsingleton.elim` on $\mathrm{Hom}_{\mathrm{Alg}/L}(P, A)$ proves that **every $\tau \in (A \simeq_{\mathrm{alg}[L]} A)$ fixes $P$ pointwise** (`hfix` at `:17`--`20`)! Meanwhile $A / P$ is algebraic, separable (`isSeparable_of_perfectField`), and normal, hence Galois (`:12`--`16`), so $\mathrm{Aut}_P(A)$ *is* compact, and scalar restriction $\mathrm{Aut}_P(A) \to \mathrm{Aut}_L(A)$ is a continuous surjection (`hsurj`, `hcont` at `:25`--`48`), making $\mathrm{Aut}_L(A)$ the continuous image of a compact space!
- **Frattini pullback bound (`levelQuotientKernelLe_gen` at `:110`--`161`):** First, `frattiniSeries_le_map_of_surjective` (`:51`--`84`) proves by induction on $i$ (using compactness to keep mapped closed normal closures closed!) that $\Phi_j^{(l)}(D) \le \mathrm{rs}(\Phi_j^{(l)}(G))$. If $g \in \mathrm{rs}^{-1}(\Phi_j^{(l)}(D))$ were outside $N'_j := \overline{\langle\langle I \rangle\rangle \cdot \Phi_j^{(l)}(G)}$, Krull neighborhoods of $1$ find an open normal subgroup $M \trianglelefteq_o G$ with $g M \cap N'_j = \emptyset$ (`:135`--`146`). Setting $N = N'_j \cdot M$, $N$ is open normal and contains $\Phi_j^{(l)}(G)$, so every element of the finite quotient $G / N$ has $l$-power order (`levelQuotientKernelLe_idx` at `:86`--`108`), giving $[G : N] = l^a$! Since $I \subseteq N$, the maximal-pro-$l$-tame hypothesis `hE` forces $\ker(\mathrm{rs}) \le N$ (`:151`); writing $\mathrm{rs}(g) = \mathrm{rs}(h)$ with $h \in \Phi_j^{(l)}(G) \le N'_j \le N$ gives $g = h (h^{-1} g) \in N = N'_j M$, contradicting $g M \cap N'_j = \emptyset$ (`:152`--`161`)!

---

## 5. What we learn

- **Row-echelon Weierstrass pole bases replace $\mathcal{M}_{g, n}$ by first-order field tuples (`CanonicalBasis.lean:9`, `LimitsOfCurves/CanonicalBases.lean:11`):** Once $n \ge 2g + 2$, fixing one puncture $S_0$ as the pole locus and row-reducing $L((2g+1) S_0)$ against evaluations at $(S_1, \dots, S_n)$ kills all projective/automorphism gauge ambiguity at the level of individual elements of $L$, so ultraproducts of pointed curves need zero scheme-theoretic stable-reduction or stack-compactness machinery!
- **Perfect-closure restriction gives Krull compactness for arbitrary algebraic closures (`FrobeniusMatching/LevelKernel.lean:9`):** Routing $\mathrm{Aut}_L(A)$ through `perfectClosure L A` cleanly factors out pure inseparability in 40 lines of Lean without touching Mathlib's Galois-only Krull topology API.

---

## 6. Human sources

- Karl Weierstrass, *Vorlesungen ueber die Theorie der Abelschen Transcendenten*, Mathematische Werke, Bd. IV, Mayer & Mueller, Berlin, 1902 (Weierstrass gap theorem: exactly $g$ pole-number gaps in $\{1, \dots, 2g - 1\}$).
- Wei-Liang Chow and Bartel L. van der Waerden, *Zur algebraischen Geometrie. IX. Ueber zugeordnete Formen und algebraische Systeme von algebraischen Mannigfaltigkeiten*, Math. Ann. **113** (1937), 692--704 (Chow forms encoding zero-dimensional cycles / unordered finite point tuples via products of linear forms).
- Michael D. Fried and Moshe Jarden, *Field Arithmetic*, 3rd ed., Ergebnisse der Mathematik und ihrer Grenzgebiete (3) **11**, Springer, Berlin, 2008, Ch. 1, 7, 18 (Krull topology, ultraproducts of function fields, and Frattini covers).
- *Unfound constructions after literature search:* The row-echelon canonical Weierstrass pole-number basis `Cu.IsCanonicalBasis` for $n \ge 2g + 2$ together with its ultrafilter limit theorem `limit_curves_canonical_bases`: none found (searched: `"Weierstrass gap" "pole numbers" "ultraproduct" "moduli" "2g + 2"`, `"canonical basis" "pole numbers" "marked curve" "Chow form"`).

---
