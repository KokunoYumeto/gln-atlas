# T407: `Reciprocity.RegularWeight.Heights`

*Written by `Gemini 4 Carbon at high effort` (`w01`, Phase 2 proof walkthrough).*

## 1. What the topic builds and why

`Reciprocity.RegularWeight.Heights` (`4` files, `3,355` lines, `340` declarations) constructs the positive-definite Hermitian symmetric-space cells, adelic lattice-height product formulas, Hadamard / short-vector isotropic subspace reductions, congruence torsion-freeness, and Cayley-transform weak-approximation $S$-projections for $\mathrm{GL}_N(E)$ and quasi-split $\mathrm{U}(r, r)(E)$ over CM fields $E$.

Within `out/MAP.md` (`MAP_5.md`, `Reciprocity` group), `T407` imports `T001` (`5` edges), `T042` (`3`), `T200` (`3`), `T279` (`2`), `T116` (`2`), and `T469` (`2`), and feeds `T066` (`Reciprocity.RegularWeight.HomologicalAlgebra` -- Borel--Serre reduction theory, `7` edges), `T029` (`AutomorphicForms`, `4`), `T015` (`2`), `T043` (`1`), and `ArtinConjecture` topics `T098`, `T504`, and `T024` (`3` edges). All `4` modules lie in the import closure of `20+` of the `29` `Results.*` theorems (`262` theorems reached uniformly across the reciprocity, functoriality, and $L$-function `Results`).

---

## 2. The definitions

- **Normalized Hermitian Cells `PosDefHermitianCell E N`, `archimedeanHeight`, and `normalizedHeightGL`** (`Reciprocity.RegularWeight.Heights.UnitaryReduction.CellsAndHeights:27`, `Reciprocity.RegularWeight.Heights.UnitaryReduction.CellsAndHeights:36`, `Reciprocity.RegularWeight.Heights.UnitaryReduction.CellsAndHeights:68`):
  - `PosDefHermitianCell E N` (`line 36`) is the space of tuples $Q = (Q_w)_{w \in \mathrm{CP}(E)}$ of $N \times N$ positive-definite Hermitian matrices satisfying the determinant-one normalization $\prod_{w \in \mathrm{CP}(E)} \det(Q_w) = 1$, acted on by $\gamma \in \mathrm{GL}_N(E)$ via `(actionNormalisingFactor \gamma) \cdot ((\gamma_w^{-1})^* Q_w \gamma_w^{-1})` where $\operatorname{actionNormalisingFactor}(\gamma) = (\prod_w |\det \gamma_w|^2)^{1 / (N |\mathrm{CP}(E)|)}$ (`lines 38, 55`).
  - `archimedeanHeight Q v` (`line 27`) is $\prod_{w \in \mathrm{CP}(E)} \operatorname{Re}(v_w^* Q_w v_w)$ for $v \in E^N$, and `normalizedHeightGL Q g v` (`line 68`) is $\operatorname{archimedeanHeight}(Q, v) \cdot \operatorname{finiteLatticeHeight}(g, v) \cdot \operatorname{detF}(g)^{1/N}$, invariant under both $E^\times$-scaling of $v$ and diagonal $\mathrm{GL}_N(E)$-action (`HtAll`, `line 100`).
  *Comparison with classical notion:* Adelic Humbert/Hermitian reduction-theory height on $\mathrm{GL}_N(\mathbb{A}_E)$ over a CM field $E$, parametrizing $\prod_{w \mid \infty} \mathrm{GL}_N(\mathbb{C})/\mathrm{U}(N)$ modulo the global real split center $\mathbb{R}_{>0}$.

- **Unitary Hermitian Majorants `MajorantCell E`** (`Reciprocity.RegularWeight.Heights.UnitaryReduction.CellsAndHeights:71`):
  `MajorantCell E` is the space of tuples $Q = (Q_w)_{w \in \mathrm{CP}(E)}$ of $2r \times 2r$ positive-definite Hermitian matrices satisfying the involutive majorant equation
  $$Q_w \cdot S \cdot Q_w \;=\; S, \qquad S = \mathtt{EvenFormMatrix}(r, \mathbb{C}),$$
  acted on directly (with no determinant rescaling needed, since $|\det \gamma_w| = 1$ on unitary elements, or rather $Q_w S Q_w = S$ is preserved on the nose!) by $\gamma \in \mathrm{U}(r, r)(E)$ via $(\gamma_w^{-1})^* Q_w \gamma_w^{-1}$ (`actU`, `line 82`).
  *Comparison with classical notion:* Exact Borel / Siegel space of Hermitian majorants of an indefinite Hermitian form of signature $(r, r)$.

---

## 3. The main theorems

1. **Short-Vector Mutual Orthogonality and Standard Lagrangian Cusp Reduction (`short_vectors_orthogonal`, `witt_isotropic_mem_standard_lagrangian`, `smallU`, and `smallG`)** (`Reciprocity.RegularWeight.Heights.UnitaryReduction.HadamardInequality:262`, `Reciprocity.RegularWeight.Heights.UnitaryReduction.HadamardInequality:288`, `Reciprocity.RegularWeight.Heights.UnitaryReduction.HadamardInequality:313`, `Reciprocity.RegularWeight.Heights.UnitaryReduction.HadamardInequality:315`):
   - (`short_vectors_orthogonal`, `line 262`): For any unitary majorant $Q \in \mathtt{MajorantCell}(E)$, finite-adelic unitary element $g \in \mathrm{U}(r, r)(\mathbb{A}_E^f)$, and vectors $v, v' \in E^{2r}$,
     $$\operatorname{archimedeanHeight}(Q, v)\operatorname{finiteLatticeHeight}(g, v) < 1 \;\wedge\; \operatorname{archimedeanHeight}(Q, v')\operatorname{finiteLatticeHeight}(g, v') < 1 \implies \langle v, v' \rangle_S = 0.$$
   - (`witt_isotropic_mem_standard_lagrangian`, `line 288`): Every totally $S$-isotropic $E$-subspace $W \subseteq E^{2r}$ is mapped by some rational unitary element $\gamma \in \mathrm{U}(r, r)(E)$ into the standard Lagrangian first-block cusp $(\gamma v)_{\mathrm{inr}} = 0$ (yielding `smallU` and analogously Hadamard determinant-orthogonality `smallG`).

2. **General-Linear $S$-Projection and Congruence Torsion-Freeness (`partGL` and `congruenceTorsionFree_holds_3`)** (`Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks:552`, `Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks:553`):
   Prove `IntegralDuality.PartGL` (`partGL_holds`, `line 530`: existence of idempotent finite-place $S$-projections and dense rational weak approximation on $\mathrm{GL}_N(\mathbb{A}_E^f)$) and `IntegralDuality.CongruenceTorsionFree` (`line 553`).

3. **Cayley-Transform Weak Approximation and Conjugate-Stable $S$-Projection on $\mathrm{U}(r, r)$ (`weakAppU` and `unitarySPartExists_holds_2`)** (`Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks:981`, `Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks:1036`):
   For any CM field $E$, finite place set $S \subset \mathtt{Pl}(E)$, open neighborhoods $J_w \ni 1$ in $\mathrm{GL}_{2r}(E_w)$, and $g \in \mathrm{U}(r, r)(\mathbb{A}_E^f)$, there exists a rational unitary matrix $\gamma \in \mathrm{U}(r, r)(E)$ with $(\gamma g)_w \in J_w$ for all $w \in S$ (`weakAppU`), proving `IntegralDuality.UnitarySPartExists` (`unitarySPartExists_holds_2`) whenever $\bar{S} = S$.

---

## 4. The proofs, worked through

### Proof 1: Product-Formula Short-Vector Orthogonality on $\mathrm{U}(r, r)$ (`HadamardInequality`)

*Conceptual idea.* Why must *all* sufficiently short rational vectors $v \in E^{2r}$ with respect to a majorant $(Q, g)$ span a totally isotropic subspace (pointing into a single parabolic boundary cusp)? Because the pairing $\alpha := \langle v, v' \rangle_S \in E$ is a rational scalar! If $\alpha \neq 0$, the CM number-field product formula says $\prod_{w \in \mathrm{CP}(E)} |\alpha|_w^2 \cdot \prod_{u \nmid \infty} |\alpha|_u = 1$. At every complex place $w$, the majorant relation $Q_w S Q_w = S$ implies Cauchy--Schwarz $|\langle v_w, v'_w \rangle_S|^2 \le (v_w^* Q_w v_w)(v'^*_w Q_w v'_w)$ (`bound_S`), while at every finite place $u$, unitary invariance $g^* S g = S$ bounds $|\alpha|_u$ by the product of local lattice max-norms at $\bar{u}$ and $u$! Multiplying over all places gives $1 \le H_{\mathbb{A}}(v) H_{\mathbb{A}}(v')$, contradicting $H_{\mathbb{A}}(v) < 1$ and $H_{\mathbb{A}}(v') < 1$!

*Step-by-step derivation (`Reciprocity.RegularWeight.Heights.UnitaryReduction.HadamardInequality:217-315`):*
1. **Finite-place conjugate-paired ultrametric bound (`loc_hS`, `finprod_norm_herm_le_finiteLatticeHeight_mul`, `lines 217-260`):** At any finite place $u \in \mathtt{Pl}(E)$, $|a_i^* b_j|_u = |a_i|_{\bar{u}} |b_j|_u$, so the ultrametric triangle inequality bounds $|\langle a, b \rangle_S|_u \le \|a_{\bar{u}}\|_\infty \|b_u\|_\infty$ (`loc_hS`, `lines 217-230`). Writing $\langle v, v' \rangle_S = \langle g^{-1} v, g^{-1} v' \rangle_S$ (`hS_inv g^{-1}`, `line 253`) and reindexing the finite product over $u \mapsto \bar{u}$ via `finprod_comp_equiv cPerm` (`lines 255-260`) proves $\prod_u |\langle v, v' \rangle_S|_u \le H_f(g, v) H_f(g, v')$.
2. **Archimedean majorant bound and product-formula contradiction (`arch_S`, `short_vectors_orthogonal`, `lines 240-275`):** Multiplying `bound_S` over $w \in \mathrm{CP}(E)$ gives $\prod_w |\langle v, v' \rangle_S|_w^2 \le H_\infty(Q, v) H_\infty(Q, v')$ (`arch_S`, `lines 240-245`). If $\langle v, v' \rangle_S \neq 0$, the product formula `fin_of_ne` (`line 266`) gives $1 = (\prod_u |\langle v, v' \rangle_S|_u)(\prod_w |\langle v, v' \rangle_S|_w^2) \le (H_\infty(Q, v) H_f(g, v))(H_\infty(Q, v') H_f(g, v')) < 1 \cdot 1 = 1$, a contradiction (`lines 271-275`).
3. **Witt embedding into the standard Lagrangian (`witt_isotropic_mem_standard_lagrangian`, `lines 288-301`):** Any totally isotropic subspace $W$ embeds into a maximal isotropic Lagrangian $M$ of dimension $r$ (`exists_lagrangian_ge`, `line 292`), which Witt's theorem (`wittIsotropicSubspaceIsCusp_holds`, `line 294`) represents as $g(\text{standard Lagrangian})$ for $g \in \mathrm{U}(r, r)(E)$; taking $\gamma = g^{-1}$ (`uni_inv`, `line 277`) sends every $v \in W$ into the first-block Lagrangian where $(\gamma v)_{\mathrm{inr}} = 0$.

---

### Proof 2: Rational Cayley Parametrization and Weak Approximation on $\mathrm{U}(r, r)$ (`MajorantBlocks`)

*Step-by-step derivation (`Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks:953-1049`):*
Unlike $\mathrm{GL}_N(E)$, where $M_N(E)$ is open-dense in $M_N(E_w)$ so linear strong approximation (`approx`, `lines 515-528`) directly approximates any local element, $\mathrm{U}(r, r)(E)$ is a quadratic/Hermitian hypersurface inside $M_{2r}(E)$! `weakAppU` (`lines 981-1028`) rationalizes $\mathrm{U}(r, r)$ via the $S$-skew-Hermitian Cayley chart:
1. Given $g \in \mathrm{U}(r, r)(\mathbb{A}_E^f)$ and finite set $S$, `exists_At S g` (`line 983`) chooses a norm-one scalar $l \in E$ ($l \bar{l} = 1$) and an adelic skew-Hermitian matrix $A_t = \operatorname{unitaryLieAlgebraProj}_{1/2}(A_t)$ such that at every $w \in S$, $\det(I - A_{t, w}) \neq 0$ and $l \cdot \operatorname{cayleyParam}(A_{t, w}) \cdot g_w = I$, where $\operatorname{cayleyParam}(M) = 2(I - M)^{-1} - I = (I + M)(I - M)^{-1}$.
2. By continuity of $(I - \operatorname{proj}(B)_w)^{-1}$ near $B = A_t$ (`tendsto_approximatingMatrixAt`, `lines 953-975`), there is an open neighborhood $t \ni A_t$ in $M_{2r}(\mathbb{A}_E^f)$ on which $\det(I - \operatorname{proj}(B)_w) \neq 0$ and $l \cdot \operatorname{cayleyParam}(\operatorname{proj}(B)_w) \cdot g_w \in J_w$ for all $w \in S$ (`lines 984-999`).
3. Strong approximation on the *linear* matrix space $M_{2r}(E) \hookrightarrow M_{2r}(\mathbb{A}_E^f)$ (`strongApproximation_finiteAdeles`, `lines 1000-1002`) picks a rational matrix $q \in M_{2r}(E) \cap t$. Projecting $q$ via $\operatorname{unitaryLieAlgebraProj}_{1/2}(q)$ (skew-Hermitian) and applying $l \cdot \operatorname{cayleyParam}$ produces an exact rational unitary element $\gamma \in \mathrm{U}(r, r)(E)$ (`cayleyParam_unitary`, `lines 1015-1018`) satisfying $(\gamma g)_w \in J_w$ for all $w \in S$ (`lines 1019-1027`). Finally, when $\bar{S} = S$, the indicator adele $\mathbf{1}_S$ is self-conjugate (`star_indicatorAdele`, `line 567`), yielding the idempotent $S$-component projection `unitarySPart_2 S hS` and `unitarySPartExists_holds_2` (`lines 1036-1048`).

---

## 5. What we learn

1. **Product-formula threshold $1$ for short-vector isotropy (`short_vectors_orthogonal`, `HadamardInequality:262`).** Because the majorant condition $Q_w S Q_w = S$ needs no constant-factor slack in Cauchy--Schwarz ($|\langle v_w, v'_w \rangle_S|^2 \le (v_w^* Q_w v_w)(v'^*_w Q_w v'_w)$ with constant $1$) and finite places pair $u$ against $\bar{u}$ with ultrametric constant $1$, the exact strict threshold $H_\infty(Q, v) H_f(g, v) < 1$ forces mutual $S$-orthogonality of all short rational vectors with *zero* dimension-dependent constants!
2. **Scalar-shifted Cayley chart $l \cdot (2(I - A)^{-1} - I)$ reduces weak approximation on $\mathrm{U}(r, r)$ to linear strong approximation on $M_{2r}(E)$ (`MajorantBlocks:981`).** Multiplying the standard Cayley transform by a single norm-one CM scalar $l \in E^1$ avoids the $\det(I + U) = 0$ exceptional hyperplane simultaneously across all finitely many places $w \in S$, reducing unitary weak approximation to linear density of $E \subset \mathbb{A}_E^f$.

---

## 6. Human sources

- A. Borel and Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Annals of Mathematics (2) 75 (1962), no. 3, pp. 485-535; and A. Borel, *Introduction aux groupes arithmetiques*, Actualites Scientifiques et Industrielles, No. 1341, Hermann, Paris, 1969.
- V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, translated by R. Rowen, Pure and Applied Mathematics, Vol. 139, Academic Press, Boston, MA, 1994.

*Notes on attribution and novelty:*
- Hermitian majorants $Q S Q = S$, product-formula short-vector orthogonality, and reduction of short-vector flags to standard parabolic/Lagrangian cusps (`PosDefHermitianCell`, `MajorantCell`, `short_vectors_orthogonal`, `witt_isotropic_mem_standard_lagrangian`) follow the classical Hermitian reduction theory of Borel and Harish-Chandra (1962) and Borel (1969).
- Rationality and weak approximation for unitary groups via the Cayley parametrization of skew-Hermitian matrices (`weakAppU`, `MajorantBlocks:981`) follow Platonov and Rapinchuk (1994, Chapter 7, Section 7.1).

---
