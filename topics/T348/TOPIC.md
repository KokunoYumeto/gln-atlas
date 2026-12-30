# T348: `Reciprocity.RegularWeight.RealGroups`

*Written by `Gemini 4 Carbon at high effort` (`w01`, Phase 2 proof walkthrough).*

## 1. What the topic builds and why

`Reciprocity.RegularWeight.RealGroups` (`9` files, `5,556` lines, `263` declarations) supplies the archimedean Lie-group, $(\mathfrak{g}, K_\infty)$-cohomology, and Hermitian symmetric-domain infrastructure of `Reciprocity.RegularWeight`, split evenly across two geometric regimes:
1. **`ComplexPlace` (`5` files, `1,995` lines: `Casimir`, `CoefficientSystem`, `ExteriorContraction`, `HarmonicModule`, `MatrixCoefficients`):** Algebraic tensor coefficient systems $|\det g|^{-s}(\xi(g) \otimes \xi'(\bar{g}))$ on $\mathrm{GL}_N(\mathbb{C}) / U(N)$, Kuga's formula equating vanishing of the Hodge Laplacian ($d = 0, d^* = 0$) on product symmetric spaces to scalar Casimir eigenvalues, and Clozel's cohomological infinity-type identification (`wtN_holds`, `archN_holds`) for cuspidal representations of $\mathrm{GL}_N(\mathbb{A}_E)$ over CM fields $E$.
2. **`UnitaryDomain` (`4` files, `3,561` lines: `AxisLineCharts`, `BorelElements`, `FrameCoordinates`, `HolomorphicUniformisation`):** Holomorphic tube-domain / Siegel upper-half-space coordinates $\tau = Z_1 Z_2^{-1}$ on the quasi-split unitary negative-frame domain $\mathcal{D}_{r, r}$ (`-(Z^* S Z) > 0`), Borel Iwasawa basepoint translates, and Petersson strip-growth bounds (`growth_of_monodromy`) along nilpotent unipotent cusp arcs.

Within `out/MAP.md` (`MAP_5.md`, `Reciprocity` group), `T348` imports `T029` (`AutomorphicForms`, `14` edges), `T042` (`Functoriality.SmallRank.RealGroups`, `12`), `T039` (`10`), `T017` (`6`), and `T200` (`Analysis`, `4`), and feeds `T029` (`12` edges), `T062` (`ModuliSpaces`, `5`), `T024` (`ArtinConjecture.GaloisFields.AutomorphicForms`, `5`), `T217` (`Schemes`, `3`), and five further `ArtinConjecture` topics (`T290`, `T180`, `T087`, `T063`, `T098`). All `9` modules lie in the import closure of `20+` of the `29` `Results.*` theorems (`318` theorems reached uniformly across the reciprocity, functoriality, and $L$-function `Results`).

---

## 2. The definitions

- **Complex-Place Tensor Coefficient Systems and Casimir Parameters** (`Reciprocity.RegularWeight.RealGroups.ComplexPlace.MatrixCoefficients:17`):
  `IsTensorCoefficientSystem xi xi' s c` parameterizes finite-dimensional algebraic representations of $\mathrm{GL}_N(\mathbb{C})$ viewed as a real group via $|\det g|^{-s}(\xi(g) \otimes \xi'(\bar{g}))$, paired with compact-torus weights on $\bigwedge^\bullet \mathfrak{p}^* \otimes V$ and the scalar Casimir eigenvalue `(w i).cas` matched against harmonic $(\mathfrak{g}, K_\infty)$-cochains (`SmoothInvariantCochains`).
  *Comparison with classical notion:* Same as the standard Harish-Chandra / Clozel algebraic coefficient representation of $\operatorname{Res}_{\mathbb{C}/\mathbb{R}} \mathrm{GL}_N$ and its Casimir scalar on cohomological unitary/tempered principal series.

- **Siegel Tube-Domain Coordinate `matrixTauCoord` on $\mathrm{U}(r, r)$ Frames** (`Reciprocity.RegularWeight.RealGroups.UnitaryDomain.FrameCoordinates:20`):
  For a $2r \times r$ complex frame $Z = \binom{Z_1}{Z_2} \in M_{(\mathrm{Fin}\,r \oplus \mathrm{Fin}\,r) \times \mathrm{Fin}\,r}(\mathbb{C})$ satisfying the negative-definiteness condition $-(Z^* S Z) > 0$ with $S = \begin{psmallmatrix} 0 & I_r \\ I_r & 0 \end{psmallmatrix}$ (`Sfm C`), `det_ne_of_neg` (`line 25`) proves $\det(Z_2) \neq 0$, and `matrixTauCoord Z := Z.toRows_1 * Z.toRows_2^{-1}` (`line 20`) defines the $r \times r$ complex chart coordinate $\tau(Z) = Z_1 Z_2^{-1}$, invariant under right $\mathrm{GL}_r(\mathbb{C})$ frame changes (`matrixTauCoord_mul`, `line 38`).
  *Comparison with classical notion:* Classical tube-domain realization $\{\tau \in M_r(\mathbb{C}) : -(\tau + \tau^*) > 0\}$ (up to $i$-rotation, the Hermitian upper half-space $\mathcal{H}_r$) of the Grassmannian $\mathrm{U}(r, r) / (\mathrm{U}(r) \times \mathrm{U}(r))$.

---

## 3. The main theorems

1. **Factorwise Kuga Formula on Product Symmetric Spaces (`ent_lap` and `casimir_entry_of_harmonic`)** (`Reciprocity.RegularWeight.RealGroups.ComplexPlace.MatrixCoefficients:363`, `Reciprocity.RegularWeight.RealGroups.ComplexPlace.MatrixCoefficients:402`):
   For any product of symmetric spaces $(S_i)_{i \in I}$ of common sign $s \in \{\pm 1\}$, unitary continuous representation $\pi$ of $\prod_i G_i$, and smooth invariant harmonic cochain $x$ ($d x = 0$ and $d^* x = 0$), every factor slice `slS x i e0` is individually closed and coclosed (`ent_lap`, `line 363`), and the $i$-th factor Casimir operator acts on every component $x(p)$ by the scalar $(w_i).\mathrm{cas}$:
   $$\operatorname{Casimir}_{S_i, \pi_i}\bigl(\operatorname{ent}_i(x(p))\bigr) \;=\; (w_i).\mathrm{cas} \cdot x(p) \quad (\mathtt{casimir\_entry\_of\_harmonic},\text{ line } 402).$$

2. **Archimedean Cohomological Realization and Clozel Infinity-Type Constraint (`archN_holds` and `wtN_holds`)** (`Reciprocity.RegularWeight.RealGroups.ComplexPlace.HarmonicModule:420`, `Reciprocity.RegularWeight.RealGroups.ComplexPlace.HarmonicModule:418`):
   - (`arch`, `archN_holds`, `lines 397, 420`): Assuming `CuspFormPurity` and `TemperedPrincipalSeriesCochains`, every cuspidal representation $\Pi$ of $\mathrm{GL}_{n+1}(\mathbb{A}_E)$ over a CM field $E$ of algebraic weight $l.a$ has unitary half-exponent norm twist $\Pi \otimes |\det|^{l.\mathrm{ex}/2}$ (`triv_arch`, `line 346`) occurring with a nonzero harmonic archimedean cochain $y \neq 0$ in `Zs`;
   - (`wtN_holds`, `line 418`): Deduces the exact archimedean infinity-type and cohomological degree bounds (`InfinityTypeDegree.wt_of`, `InfinityTypeDegree.deg`) from a nonzero harmonic cochain realization.

3. **Right-$\mathrm{GL}_r(\mathbb{C})$ Quotient Characterization of `matrixTauCoord` (`det_ne_of_neg` and `eq_mul_of_matrixTauCoord_eq`)** (`Reciprocity.RegularWeight.RealGroups.UnitaryDomain.FrameCoordinates:25`, `Reciprocity.RegularWeight.RealGroups.UnitaryDomain.FrameCoordinates:46`):
   Every negative frame $-(Z^* S Z) > 0$ has invertible lower block $Z_2 \in \mathrm{GL}_r(\mathbb{C})$, and two negative frames $Z, Z'$ have $\operatorname{matrixTauCoord}(Z) = \operatorname{matrixTauCoord}(Z')$ if and only if $Z' = Z \cdot (Z_2^{-1} Z'_2)$.

4. **Petersson Factor Monotonicity and Unipotent Strip Polynomial Growth (`peterssonFactor_le_unipotent_action` and `growth_of_monodromy`)** (`Reciprocity.RegularWeight.RealGroups.UnitaryDomain.AxisLineCharts:381`, `Reciprocity.RegularWeight.RealGroups.UnitaryDomain.AxisLineCharts:427`):
   - (`peterssonFactor_le_unipotent_action`): For any unitary monodromy element $\gamma \in \mathrm{U}(r, r)(F)$ satisfying nilpotency $E^2 = (\gamma - I)^2 = 0$ and positivity along $i \mathbb{R}_{\ge 0}$ (`IsMon`), every negative frame $P$ and $s \in \mathbb{C}$ with $\operatorname{Im}(s) \ge 0$ satisfies $\operatorname{petF}(P) \le \operatorname{petF}((I + s E) P)$;
   - (`growth_of_monodromy`): `DiscMonodromyDichotomy F -> PGrowS F` (polynomial growth $\|f(\Phi(w))\| \le \sqrt{K} (\operatorname{Im} w)^d$ of $\Gamma$-invariant holomorphic forms along unipotent cusp strips in the upper half-plane).

---

## 4. The proofs, worked through

### Proof 1: Double-Sum Factor Splitting of Kuga's Formula (`MatrixCoefficients`) and Archimedean Harmonic Assembly (`HarmonicModule`)

*Step-by-step derivation:*
1. **Why $d x = 0, d^* x = 0$ on a product forces $d_i = 0, d_i^* = 0$ on each factor (`MatrixCoefficients:363-401`):** For each factor $i \in I$ and multi-index $e$, let $f_i(e) := \operatorname{qf}_{w_i}(\operatorname{ent}_i(x(e_J(e))))$ be the Kuga quadratic form on factor $i$, and let $N_i(e) := \|d_i^*(x_{i,e})\|^2 + \|d_i(x_{i,e})\|^2 \ge 0$ be the factor-$i$ Dirichlet energy of the slice `slS x i e` (`lines 366-368`). Summing $f_i$ over updates at coordinate $i$ equals $N_i(e)$ (`sum_quadraticForm_eq_norm_sq_add`, `line 369`), so summing over *all* multi-indices $e$ gives $\sum_e N_i(e) = |\mathcal{P}(\iota_i) \times \delta_i| \sum_e f_i(e) \ge 0$ (`lines 370-377`). Conversely, summing $\sum_i \sum_e f_i(e)$ in the opposite order (`Finset.sum_comm`) reconstructs the *total* product Dirichlet energy $\|d x\|^2 + \|d^* x\|^2 = 0$ (`lines 378-382`)! Since each inner sum $\sum_e f_i(e) \ge 0$ is non-negative, every factor sum vanishes (`h1`, `line 383`), hence every slice energy $N_i(e_0) = 0$, forcing $d_i^*(x_{i, e_0}) = 0$ and $d_i(x_{i, e_0}) = 0$ (`lines 384-391`). Applying single-factor `kuga_gen` (`lines 405-415`) immediately yields $\Omega_i(\operatorname{ent}_i(x(p))) = (w_i).\mathrm{cas} \cdot x(p)$.
2. **Unitary central-character normalization and archimedean harmonic cochains (`HarmonicModule:341-412`):** Over a CM field $E$, `RP E` is empty (`line 349`) and $\sum_{\tau : E \hookrightarrow \mathbb{C}} \sum_{j=0}^n l.a(\tau, j) = l.\mathrm{ex} \cdot (n+1) |\mathrm{CP}(E)|$ (`lines 358-365`). Summing `(Pi.twAbs (l.ex / 2)).inf tau` (`inf_arch`, `line 341`, using $\sum_j \rho_B(n+1)_j = 0$ via `rho_sum`) cancels $-l.\mathrm{ex}(n+1)|\mathrm{CP}(E)| + 2 |\mathrm{CP}(E)| (n+1)(l.\mathrm{ex}/2) = 0$, proving triviality of the split real central character exponent $s = 0$ (`triv_arch`, `lines 346-371`). Then at each complex place $i$, `fac` (`lines 388-395`) combines `CuspFormPurity` (`hP`), `TemperedPrincipalSeriesCochains` (`hL`), and `Co_dense` (`exists_smooth_cochain_ne_zero`, `line 373`) to produce a nonzero smooth relative Lie cochain with scalar Casimir eigenvalue `(u.c i).cas`, and `arch` (`lines 397-412`) tensors the factor cochains (`nvp`) and transports them into the global harmonic space `Zs` (`trans_H`).

---

### Proof 2: Tube Coordinates (`FrameCoordinates`) and Petersson Strip Monotonicity (`AxisLineCharts`)

*Step-by-step derivation:*
1. **Non-vanishing lower block (`FrameCoordinates:25-36`):** If $\det(Z_2) = 0$, pick $0 \neq x \in \mathbb{C}^r$ with $Z_2 x = 0$; then $Z x = \binom{Z_1 x}{0}$, and because $S \binom{u}{0} = \binom{0}{u}$ (`splitForm_mulVec_eq_elim`, `line 22`), $x^* (-(Z^* S Z)) x = -\binom{Z_1 x}{0}^* \binom{0}{Z_1 x} = 0$, contradicting positive-definiteness of $-(Z^* S Z)$!
2. **Monotonicity of the Petersson determinant along nilpotent unipotent rays (`AxisLineCharts:381-410`):** Let $E = \gamma - I$ satisfy $(I + E)^* S (I + E) = S$ and $E^2 = 0$. Expanding `-(( (I + s E) P )^* S ( (I + s E) P ))` via `form_unip` (`line 395`) gives $A_0 + (\operatorname{Im} s) B$ where $A_0 = -(P^* S P) > 0$ and $B = -2 i P^* S E P$. Because `IsMon E` guarantees $A_0 + y B > 0$ for *all* $y \ge 0$ along the imaginary axis $s = i y$ (`hpd`, `lines 396-403`), $B$ must be **positive semidefinite** (`posSemidef_of_posDef_add_smul`, `line 404`: any negative eigenvalue of $B$ would violate positive-definiteness for large $y \gg 0$!). Determinant monotonicity on Hermitian matrices $0 < A_0 \le A_0 + (\operatorname{Im} s) B$ (`det_mono`, `line 405`) then gives $\det A_0 \le \det(A_0 + (\operatorname{Im} s) B)$ for all $\operatorname{Im} s \ge 0$, hence $\operatorname{petF}(P) \le \operatorname{petF}((I + s E) P)$.
3. **Strip growth from fundamental-strip periodicity (`AxisLineCharts:427-470`):** Along the holomorphic unipotent arc $\Phi(w) = P + w Q$, $\Gamma$-automorphy of $f$ makes $w \mapsto f(\Phi(w))$ periodic of period $1$ (`hper`, `lines 447-449`), so `per_floor` shifts $w$ to $w' = w - \lfloor \operatorname{Re} w \rfloor$ inside the bounded vertical strip $|\operatorname{Re} w'| \le 1$ with $\operatorname{Im} w' = \operatorname{Im} w$ (`lines 453-458`). On $|\operatorname{Re} w'| \le 1$, the majorant disc bound `hd` gives $\|f(\Phi(w'))\|^2 \operatorname{petF}(\Phi(w'))^k \le C (\operatorname{Im} w)^d$ (`line 459`), and substituting $\operatorname{petF}(P)^k \le \operatorname{petF}(\Phi(w'))^k$ from `peterssonFactor_le_unipotent_action` (`lines 460-465`) divides out the constant $\operatorname{petF}(P)^k > 0$ to yield $\|f(\Phi(w))\|^2 \le (C / \operatorname{petF}(P)^k)(\operatorname{Im} w)^d$.

---

## 5. What we learn

1. **Asymptotic ray positivity $A_0 + y B > 0$ ($y \ge 0$) gives Petersson factor monotonicity along unipotent cusp translations (`AxisLineCharts:381-410`).** Rather than computing explicit parabolic Levi/Siegel coordinates to bound Petersson weights at a cusp, nilpotency $E^2 = 0$ makes the Hermitian form linear in $\operatorname{Im}(s)$, so preservation of the domain $\mathcal{D}_{r,r}$ along $i \mathbb{R}_{\ge 0}$ forces $B \ge 0$ and $\operatorname{petF}(P) \le \operatorname{petF}((I + s E)P)$ everywhere on $\operatorname{Im}(s) \ge 0$.
2. **Coordinate-update double summation decouples Kuga's Laplacian-Casimir identity across arbitrary finite products of symmetric spaces (`MatrixCoefficients:363-391`).** Non-negativity of factorwise Dirichlet norms $\|d_i x\|^2 + \|d_i^* x\|^2 \ge 0$ lets a single harmonicity hypothesis $d x = 0, d^* x = 0$ on $\prod_{i \in I} G_i / K_i$ immediately imply harmonicity and scalar Casimir action on every individual archimedean place $i \in I$.

---

## 6. Human sources

- Y. Matsushima and S. Murakami, *On vector bundle valued harmonic forms and automorphic forms on symmetric riemannian manifolds*, Annals of Mathematics (2) 78 (1963), no. 2, pp. 365-416.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, Second Edition, Mathematical Surveys and Monographs, Vol. 67, American Mathematical Society, Providence, RI, 2000.
- L. Clozel, *Motifs et formes automorphes: applications du principe de fonctorialite*, in *Automorphic Forms, Shimura Varieties, and $L$-Functions, Vol. I (Ann Arbor, MI, 1988)*, Academic Press, Boston, MA, 1990, pp. 77-159.
- G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Mathematical Surveys and Monographs, Vol. 82, American Mathematical Society, Providence, RI, 2000.

*Notes on attribution and novelty:*
- Kuga's formula relating the Hodge Laplacian on vector-valued locally symmetric forms to the Casimir operator (`casimir_entry_of_harmonic`, `MatrixCoefficients:402`) follows Matsushima and Murakami (1963, Section 6) and Borel and Wallach (2000, Chapter II, Proposition 3.1).
- Complex-place algebraic tensor coefficient systems, central-character half-exponent normalization, and cohomological infinity-type identification (`HarmonicModule:341-420`) follow Clozel (1990, Section 3.5).
- Tube-domain coordinates $\tau = Z_1 Z_2^{-1}$ on $\mathrm{U}(r, r)$ negative frames (`FrameCoordinates:20-55`) and Koecher/Petersson Fourier-strip growth estimates (`AxisLineCharts:381-470`) follow classical Hermitian symmetric-domain uniformization (cf. Shimura 2000, Chapters 1 and 3).

---
