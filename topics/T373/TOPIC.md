# T373: `AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections`

*Written by `Gemini 4 Carbon at high effort` (`w01`, Phase 2 proof walkthrough).*

## 1. What the topic builds and why

`AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections` (`46` files, `4,466` lines) proves that for any odd prime $p$ ($p \ne 2$) and any compact pro-$p$ marked punctured surface group $(F, \alpha, \beta, x)$ carrying a jointly continuous $p$-adic inertia action $\rho : H_0 \to \mathrm{MulAut}(F)$ (`MarkedGaloisHypotheses p H0 F rho alpha beta x`), having abelian Hodge-Tate weights in $\{0, 1\}$ across open subgroups (`OnlyWeightsZeroOne p rho`) together with a strict $\chi_{\mathrm{cyc}}$-scaling section at **even a single marked cusp** $x_c$ (`AtCusp p rho (x c)`) implies the **arbitrary-depth** non-abelian Hodge-Tate augmentation decomposition `DepthAll p rho` (`conditionDOfWAtCusps_holds`, and unconditionally when $g = 0$ via `conditionDGenusZero_holds`).

Within `out/MAP.md` (`MAP_1.md`, `AnabelianGeometry` group), `T373` is the non-abelian $p$-adic Hodge-Tate depth-climbing engine of `AbsoluteGrothendieckConjecture`:
- Upstream, it imports `T235` (`SenOperatorDepthTwo`), `T345` (`MagnusFoxCusps`), `T332` (`GenusZeroAndOpenSubgroups`), and the pro-$p$ Bass-Serre graph-of-groups vertex decomposition theorem from `T256` (`ProPTrees`).
- Downstream, `T373` feeds the local $p$-adic curve reconstruction and cusp/section recognition stages of `AbsoluteGrothendieckConjecture` (leading into `T411` `CurveGroupIsomorphisms` and `T021` `Results`), directly supporting `Results.absolute_grothendieck_conjecture` (and the shared anabelian infrastructure around `Results.pro_p_grothendieck_conjecture`).

---

## 2. The definitions

- **`ConditionDOfWAtCusps` and `ConditionDGenusZero`** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Statement:6`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Statement:10`):
  For a prime $p$, open subgroup $H_0 \le I_{\mathbb{Q}_p}$ (`padicInertiaSubgroup p`), compact totally disconnected group $F$, continuous action $\rho : H_0 \to \mathrm{MulAut}(F)$, genus $g$, cusp count $n$, handle generators $\alpha, \beta : \mathrm{Fin}\,g \to F$, and cusp generators $x : \mathrm{Fin}\,n \to F$ satisfying `MarkedGaloisHypotheses p H0 F rho alpha beta x`:
  - `ConditionDOfWAtCusps p` asserts $\mathtt{OnlyWeightsZeroOne}(p, \rho) \implies \forall c,\; \mathtt{AtCusp}(p, \rho, x_c) \implies \mathtt{DepthAll}(p, \rho)$.
  - `ConditionDGenusZero p` asserts $g = 0 \implies \forall c,\; \mathtt{AtCusp}(p, \rho, x_c) \implies \mathtt{DepthAll}(p, \rho)$.
  *Comparison with classical notion:* New group-theoretic $p$-adic Hodge-Tate propagation criterion. Classically (Faltings / Andreatta-Iovita-Kim / Olsson), Hodge-Tate comparison on pro-$p$ fundamental group quotients $\mathbb{Q}_p[F]/I^N$ is proved *assuming* $F = \pi_1^{\mathrm{et}, (p)}(\overline{X})$ comes from an algebraic curve $X/\mathbb{Q}_p$. Here $F$ is an *abstract* pro-$p$ surface group without geometric structure, and `DepthAll` is deduced purely from abelian $\{0, 1\}$ Sen weights plus a single cuspidal inertia section.

- **`W0`, `truncMul`, `mu0`, `Der`, `KK`, and `Tr`** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements:10`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements:14`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements:17`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements:37`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements:44`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements:46`):
  - `W0 R n` is the finite type of words $w \in \mathrm{List}(\mathrm{Fin}\,R)$ of length $|w| \le n$, equipped with truncated concatenation multiplication $(x \star y)(w) = \sum_{u ++ v = w} x(u) y(v)$ (`truncMul`), unit $\delta_{w, []}$ (`truncOne`), and truncated Magnus embedding $\mu_0(v)(w) = \mu(v, w) \in \mathbb{C}_p$ (`mu0`).
  - For $1$-cocycles $f, f' : H \to V$ (`Coc p rho f`, `IntermediateStatements:28`), `Der p rho mu n f f' Theta` asserts the existence of an open subgroup $H_1 \le H$ and a continuous $\mathbb{Z}_p$-matrix representation $B : I_{\mathbb{Q}_p} \to \mathrm{Mat}_{\mathtt{W0}(R, n)}(\mathbb{Z}_p)$ governing the bi-twisted Magnus action $\mu(f(\sigma) \rho_\sigma(v) f'(\sigma)^{-1}, w) = \sum_{w'} B(\sigma)_{w, w'} \mu(v, w')$ on $H_1$ whose complexified Sen operator is $\Theta$.
  - `KK p Theta` is the $\mathbb{C}_p$-subspace of $\mathbb{C}_p^R$ spanned by the length-$1$ parts (`seriesLinearPart u`) of integer-weight eigenvectors $\Theta u = k u$ ($k \in \mathbb{Z}$) on `W0 R 2`.
  - `Tr p rho mu K f g` asserts that for $\Theta = \mathrm{Der}_2(f, 1)$, there exists $u : \mathtt{W0}(R, 2) \to \mathbb{C}_p$ with $u([]) = 1$, $\Theta u = 0$, and $\mathrm{lin}(u) + \mathrm{lin}(\mu_2(g)) \in K$.
  *Comparison with classical notion:* New non-abelian bi-cocycle extension of Sen's operator $\Theta_{\mathrm{Sen}}$ to truncated noncommutative Magnus algebras $\mathbb{C}_p\langle\langle X_1, \dots, X_R \rangle\rangle / (X)^{n+1}$.

---

## 3. The main theorems

1. **Arbitrary-Depth Hodge-Tate Decomposition from a Cusp Section (`conditionDOfWAtCusps_holds`, `conditionDGenusZero_holds`, `eigenvectorLinearPartsSpan_holds`)** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Main:7`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Main:9`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Main:11`):
   For every prime $p$ (`p != 2` inside `MarkedGaloisHypotheses`),
   $$\mathtt{ConditionDOfWAtCusps}(p), \qquad \mathtt{ConditionDGenusZero}(p), \qquad \mathtt{EigenvectorLinearPartsSpan}(p).$$

2. **Truncated Noncommutative Leibniz Rule and Bi-Cocycle Gauge Calculus (`derivativeLeibnizRule_holds`, `trivialSection_gauge`, `top_ker`, `top_tr_two`)** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Implications:17`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Gauge:66`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Gauge:95`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Gauge:118`):
   - (`DerivativeLeibnizRule`) If $\Theta_1 = \mathrm{Der}_n(f, f')$, $\Theta_2 = \mathrm{Der}_n(f', f'')$, and $\Theta_3 = \mathrm{Der}_n(f, f'')$, then $\Theta_3(x \star y) = \Theta_1(x) \star y + x \star \Theta_2(y)$.
   - (`top_ker` and `top_tr_two`) Any $\Theta_{f, 1}$-kernel series $u$ with $u([]) = 1$ transfers every $\Theta_{f, 1}$-eigenvector $w$ into $\mathrm{lin}(w) - w([]) \mathrm{lin}(u) \in \mathtt{KK}(p, \Theta_0)$, and two gauge witnesses $\mathtt{Tr}(K, f, g)$ and $\mathtt{Tr}(K, f, g')$ force $\mathrm{lin}(\mu_2(g^{-1} g')) \in \mathtt{KK}(p, \Theta_0)$.

3. **Length-$2$ Weight-One Gauge Trivialization (`truncated_derivation_weight_one`)** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.DerivationWeights.Main:94`):
   For any augmented derivation $\Theta$ on `W0 R 3` whose linear part is $\{0, 1\}$-diagonalizable and whose length-$\le 2$ truncation is $\mathbb{Z}$-diagonalizable, any system of $m + 1$ logarithmic cusp elements $\xi_c$ ($m$ linearly independent linear parts, $\sum_{c=0}^m \mathrm{lin}(\xi_c) = 0$, $\ell_m = 0$) satisfying $\Theta \xi_c + \ell_c \star \xi_c - \xi_c \star \ell_c = \xi_c$ admits unit gauges $u_c$ ($u_c([]) = 1$) with $(\Theta u_c + \ell_c \star u_c)(w) = 0$ for all $|w| \le 2$.

---

## 4. The proofs, worked through

### Proof 1: From Truncated Magnus Units and Bi-Cocycle Leibniz Rule to Vertex-Tree Spanning (`Assembly.Main`)

*Conceptual idea.* By depth-$2$ Sen theory (`T235`), proving arbitrary-depth Hodge-Tate diagonalizability `DepthAll p rho` reduces via open-subgroup restriction to proving `isHodgeTateAugmentationModCube` ($\mathbb{Q}_p[F]/I^3$ is Hodge-Tate), which by `HodgeTateOfEigenvectorSpan` reduces to showing that the length-$1$ projections of length-$\le 2$ $\mathbb{Z}$-eigenvectors of the untwisted Sen derivation $\Theta_0 = \mathrm{Der}_2(1, 1)$ span all of $\mathbb{C}_p^R$ ($\mathtt{KK}(p, \Theta_0) = \top$)!
How does a *single* cusp section `AtCusp p rho (x c)` span all $R$ generators of a higher-genus surface group $F$?
1. Passing to open subgroups decomposes $F$ as a pro-$p$ **graph of groups** (`ProPTrees`, `T256`) whose vertex groups $D_v$ are punctured genus-$0$ (or lower-complexity free) groups glued along boundary cusps!
2. On a punctured group with $m + 1$ boundary cusps summing to $0$ in abelianization, each boundary cusp $z_c$ twists $\rho$ by a cocycle $f_c$ (`SectionAtConjugateCusp`) so that the $p$-adic logarithm $\xi_c = \log(z_c)$ has Sen weight $1$ under $\Theta_{f_c, f_c}$. `truncated_derivation_weight_one` uses the surface relation $\sum_{c=0}^m \mathrm{lin}(\xi_c) = 0$ and the idempotence $P^2 = P$ of the $\{0, 1\}$-diagonalizable linear Sen matrix to kill the length-$2$ commutator obstruction and build a unit gauge $u_c$ with $\Theta_{f_c, 1} u_c = 0$ (`CuspSectionDerivativeProperty`).
3. Using `Assembly.Gauge` (`top_ker`, `top_tr_two`, `trivialSection_gauge`), gauge triviality at one boundary cusp of a vertex group $D_v$ forces the linear Magnus parts of *all* elements $d \in D_v$ into $\mathtt{KK}(p, \Theta_0)$ AND propagates gauge triviality to every other boundary cusp of $D_v$ (`VertexSectionsTrivial`). Walking across the Bass-Serre graph (`JumpsGenerateGroup` / `graphOfGroupsVertexTheorem_holds`) forces $\mathtt{KK}(p, \Theta_0) = \top$!

*Step-by-step derivation:*
1. **Neumann inverses in truncated Magnus algebras (`AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation:39-63`):** For $u : \mathtt{W0}(R, n) \to K$ with $u([]) = 1$, set $t = \mathtt{truncOne} - u$ so $t([]) = 0$. By induction on $k$, `iterate_truncMul_apply_eq_zero_of_length_lt` (`line 23`) shows $t^{\star k}(w) = 0$ whenever $|w| < k$; hence $t^{\star (n+1)} = 0$ on `W0 R n`, and $u' = \sum_{k=0}^n t^{\star k}$ is a two-sided `truncMul`-inverse of $u$ (`exists_truncMul_inverse`, `line 57`). Moreover (`line 65`), $\mathrm{lin}(x \star y) = x([]) \mathrm{lin}(y) + y([]) \mathrm{lin}(x)$, so $\mathrm{lin}(u') = -\mathrm{lin}(u)$.
2. **Idempotence $P^2 = P$ and length-$2$ gauge construction (`AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.DerivationWeights.Main:26-102`):** If the linear Sen matrix $P_{i, j} = \Theta([i], [j])$ is $\{0, 1\}$-diagonalizable (`isDiagonalisableZeroOne`), every eigenvalue $k_l \in \{0, 1\}$ satisfies $k_l^2 = k_l$, so `mul_self_eq_of_isDiagonalisableZeroOne` (`line 26`) gives $P^2 = P$. Extending length-$\le 2$ $\mathbb{Z}$-eigenvectors by zero into `W0 R 3` proves `IsDiagonalisableModLengthThree` (`line 68`), allowing `exists_gauge_mem_lengthFiltration_three` (`line 99`) to solve $\Theta u_c + \ell_c \star u_c \equiv 0 \pmod{|w| \ge 3}$ with $u_c([]) = 1$ from the boundary relation $\sum_c \mathrm{lin}(\xi_c) = 0$.
3. **Bi-cocycle Leibniz rule transfers twisted eigenvectors into $\mathtt{KK}(p, \Theta_0)$ (`AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Gauge:82-126`):** Given $\Theta_0 = \mathrm{Der}_2(1, 1)$, $\Theta = \mathrm{Der}_2(f, 1)$, and $u$ with $u([]) = 1$ and $\Theta u = 0$, let $u'$ be the `truncMul`-inverse of $u$ and $\Theta_2 = \mathrm{Der}_2(1, f)$. Applying the bi-cocycle Leibniz rule to $u \star u' = \mathtt{truncOne}$ (killed by $\mathrm{Der}_2(f, f)$ since $1 \in V$ is fixed) gives $u \star \Theta_2(u') = 0$, and left-multiplying by $u'$ gives $\Theta_2(u') = 0$ (`top_inv`, `line 82`). Then for any $\Theta$-eigenvector $\Theta w = k w$, the bi-cocycle Leibniz rule on $\Theta_0 = \mathrm{Der}_2(1, 1)$ via $(1, f)$ and $(f, 1)$ gives
   $$\Theta_0(u' \star w) \;=\; \Theta_2(u') \star w + u' \star \Theta(w) \;=\; 0 + k (u' \star w),$$
   so $\mathrm{lin}(u' \star w) = \mathrm{lin}(w) - w([]) \mathrm{lin}(u) \in \mathtt{KK}(p, \Theta_0)$ (`top_ker`, `line 95`)! In particular, two gauges $u, w$ for $(f, g)$ and $(f, g')$ give $\mathrm{lin}(\mu_2(g^{-1} g')) \in \mathtt{KK}(p, \Theta_0)$ (`top_tr_two`, `line 118`), and cocycle coboundary twisting `gg p rho tau f` shifts $(f, g) \mapsto (\tau f (\rho\tau)^{-1}, g \tau^{-1})$ (`trivialSection_gauge`, `line 66`).
4. **Graph-of-groups propagation to `DepthAll` (`AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Assembly.Implications:20-34` and `Assembly.Main:7-12`):** `cuspSectionDerivativeProperty_of_weightOne` (`Implications:20`) proves $\mathtt{Tr}(\top, f, 1)$ at every conjugate cusp of a basic marked group; `vertexSectionsTrivial_of_magnusImagesSpan` (`line 27`) transports $\mathtt{Tr}(\mathtt{KK}(p, \Theta_0), f, s)$ across every vertex group $D_v$ and embeds $\mathrm{lin}(\mu_2(D_v)) \subseteq \mathtt{KK}(p, \Theta_0)$; and `eigenvectorLinearPartsSpan_of_vertexSections` (`line 25`) combines this with `graphOfGroupsVertexTheorem_holds` (`Assembly.Main:11`) to conclude $\mathtt{KK}(p, \Theta_0) = \top$. Finally, `hodgeTate_of_eigenvector_span` gives mod-$I^3$ Hodge-Tate structure on every open subgroup, which `conditionDOfWAtCusps_of_restriction` (`Implications:31`) iterates to `DepthAll p rho` (and in genus $g = 0$, abelian $\{0, 1\}$ weights follow automatically from cuspidal generation, giving `conditionDGenusZero_holds` at `Assembly.Main:9`).

---

## 5. What we learn

1. **Bi-cocycle Sen derivations $\mathrm{Der}_n(f, f')$ linearize non-abelian $1$-cocycle twisting:** A $1$-cocycle $f : H \to V$ twists a group action by $v \mapsto f(\sigma) \rho_\sigma(v) f(\sigma)^{-1}$, while its left-action $v \mapsto f(\sigma) \rho_\sigma(v)$ is *not* a group automorphism of $V$. Observing that $(f, 1)$-action still acts *linearly* on truncated Magnus coordinates $\mu_n(v)$ and satisfies the compositional Leibniz rule $\mathrm{Der}_n(f, f'')(x \star y) = \mathrm{Der}_n(f, f')(x) \star y + x \star \mathrm{Der}_n(f', f'')(y)$ (`IntermediateStatements:79`, `Gauge:82-115`) turns non-abelian Galois cocycle gauge transformations into ordinary matrix calculus $u' \star w$ on finite-dimensional word spaces `W0 R 2`.
2. **A single cuspidal inertia section propagates Hodge-Tate structure across all higher-genus handles via pro-$p$ Bass-Serre trees:** Even when $g > 0$ and handles carry no local sections a priori, passing to open covers where dual graphs degenerate into trees of punctured spheres (`ProPTrees`) allows the boundary relation $\sum_c \mathrm{lin}(\xi_c) = 0$ on each sphere vertex to bootstrap $\mathtt{KK}(p, \Theta_0)$ across the entire group $F$.

---

## 6. Human sources

- S. Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138 (1999), no. 2, pp. 319-423.
- S. Sen, *Continuous cohomology and $p$-adic Galois representations*, Inventiones Mathematicae 62 (1980/81), no. 1, pp. 89-116.
- W. Magnus, *Beziehungen zwischen Gruppen und Idealen in einem speziellen Ring*, Mathematische Annalen 111 (1935), no. 1, pp. 259-280.
- J.-P. Serre, *Trees*, translated from the French by J. Stillwell, Springer-Verlag, Berlin-New York, 1980.

*Notes on attribution and novelty:*
- The classical ingredients are Magnus's noncommutative power-series embedding of free groups (Magnus 1935, Section 2), Sen's differential operator $\Theta_{\mathrm{Sen}}$ on continuous $\mathbb{C}_p$-representations (Sen 1980/81, Section 2, Theorem 4), Bass-Serre graph-of-groups generation (Serre 1980, Chapter I, Section 5), and Mochizuki's Hodge-Tate weight analysis of local pro-$p$ surface groups (Mochizuki 1999, Sections 1-2).
- For the abstract group-theoretic depth-climbing theorem `ConditionDOfWAtCusps` (`Statement`, line 6; `Assembly.Main`, line 7) -- proving arbitrary-depth non-abelian Hodge-Tate augmentation decomposition on an *abstract* pro-$p$ surface group from abelian $\{0, 1\}$ weights and a single cusp section via bi-cocycle truncated Magnus Sen derivations $\mathrm{Der}_n(f, f')$ -- no prior human publication was found (`none found`; searched: `"truncated Magnus" "Sen operator" cusp section "Hodge-Tate" pro-p surface group`, `"augmentation" "mod cube" Hodge-Tate pro-p surface group cusp section Bass-Serre`).

---
