# T264: `ArtinConjecture.AllFieldsProofs.AutomorphicForms`

*Written by `Gemini 4 Carbon at high effort` (`w01`, Phase 2 proof walkthrough).*

## 1. What the topic builds and why

`ArtinConjecture.AllFieldsProofs.AutomorphicForms` (`126` files, `10,720` lines, `658` declarations) proves the total Betti-dimension bound $\le 2^{\ell_0(E, N)}$ on regular-slope generalized Hecke eigenspaces in the arithmetic cohomology of $\mathrm{GL}_N(E)$ over totally complex number fields $E$, the local regular-slope $U_p$-generalized-eigenspace multiplicity-one bound ($\dim \le 1$), uniqueness and norm-twist compatibility of archimedean infinitesimal characters, and the Kostant Lie-algebra cohomology parabolic step for balanced eigensystems.

Within `out/MAP.md` (`MAP_3.md`, `ArtinConjecture` group), `T264` imports `T024` (`GaloisFields.AutomorphicForms`, `56` edges), `T029` (`Reciprocity.RegularWeight.AutomorphicForms`, `17`), `T098` (`13`), `T346` (`AllFieldsProofs.HeckeAlgebras`, `8`), `T017` (`7`), and `T281` (`HomologicalAlgebra`, `6`), and feeds `T232` (`AllFields.Lifts`, `31` edges -- classicality and Betti dimension control of $p$-adic automorphic lifts) and `T011` (`AllFields.EveryField`, `9` edges -- Exit EF). Across the live declaration graph, `484 / 658` declarations (`108 / 126` modules) reach Exit EF, feeding `23` of the `29` `Results.*` theorems (`18` of `26` non-alias theorems by import closure, including `Results.artin_L_entire`, `Results.galois_to_automorphic`, `Results.automorphic_to_galois`, and `Results.functoriality_all_representations`).

---

## 2. The definitions

- **Generalized Eigenspaces `gEig` and Local Regular-Slope Line Bound `ThetaMeasures.Line`** (`ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Statement:10`):
  For a $\mathbb{C}$-algebra $T$ acting on $M$ and character $\theta : T \to_{\mathbb{C}-\mathrm{alg}} \mathbb{C}$, $\operatorname{gEig}(M, \theta) := \{x \in M : \forall t \in T,\; \exists n,\; (t - \theta(t))^n x = 0\}$. `Line` asserts that for any number field $E$, $N \in \mathbb{N}$, finite place set $P \subset \mathtt{Pl}(E)$, principal congruence depths $r : P \to \mathbb{N}$, complex representation $\pi$ of $\prod_{w \in P} \mathrm{GL}_N(E_w)$ whose principal-congruence invariants $V^{K(r)}$ are finite-dimensional and irreducible under the local Hecke algebra `hk`, non-archimedean valuation $v : \mathbb{C} \to \mathbb{R}$, and parameters $x : P \to \mathrm{Fin}\,N \to \mathbb{C}^\times$ with strictly increasing valuations $v(x_{w, 0}) < v(x_{w, 1}) < \dots < v(x_{w, N-1})$ at every $w \in P$, the joint generalized eigenspace inside $V^{K(r)}$ of all dominant torus Hecke operators $\operatorname{tP}(N, P, e)$ ($e_w$ monotone) with eigenvalues $\prod_{w \in P} \prod_{i=0}^{N-1} x_{w, i}^{e_{w, i}}$ has $\mathbb{C}$-dimension $\le 1$.
  *Comparison with classical notion:* Regular-slope ($p$-adic valuation-separated) refinement of Casselman/Hida Iwahori- and principal-congruence-level Jacquet-module multiplicity one on $\mathrm{GL}_N(E_w)$, stated directly for *generalized* eigenspaces (`maxGenEigenspace`) at arbitrary prime-power congruence levels $K(p^{r_w})$.

- **Total Cohomological Generalized-Eigenspace Bound `ThetaMeasures.Betti`** (`ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Statement:21`):
  Asserts that for every totally complex number field $E$, rank $N > 0$, algebraic weight $\mathrm{wt}$ realized by $\rho : \mathrm{GL}_N(E) \to \operatorname{Aut}_{\mathbb{C}}(V)$, prime $p$, level $m : \mathtt{Pl}(E) \to \mathbb{N}$ supported above $p$, cuspidal representation $\Pi$ of $\mathrm{GL}_N(\mathbb{A}_E)$ of weight $\mathrm{wt}$, Hecke algebra $T$ matching $\Pi$ via $\theta : T \to \mathbb{C}$ on spherical Hecke operators outside $S$ and matching regular-slope eigenvalues $\theta(t) = \prod_i x_{w, i}^{e_i}$ ($v(x_{w,0}) < \dots < v(x_{w,N-1})$) on dominant $U_p$-operators $\operatorname{ut}(N, m, w, e)$ at all $w \mid p$, any $\mathbb{C}$-linearly independent families $f_k : \mathrm{Fin}(n_k) \to \operatorname{gEig}(H^k(\mathrm{GL}_N(E), \mathcal{V}_\rho)_m, \theta)$ across a finite set of cohomological degrees $k \in s$ satisfy
  $$\sum_{k \in s} n_k \;\le\; 2^{\ell_0(E, N)}, \qquad \ell_0(E, N) := \operatorname{lz}(E, N) = |\mathrm{CP}(E)| \cdot (N - 1) = \frac{[E : \mathbb{Q}]}{2}(N - 1).$$
  *Comparison with classical notion:* Extends Clozel's cuspidal $(\mathfrak{g}, K_\infty)$-cohomology dimension formula $\sum_k \dim H^k(\mathfrak{g}, K_\infty^\circ; \Pi_\infty \otimes V_{\mathrm{wt}}) = 2^{\ell_0}$ from pure cuspidal harmonic forms at spherical level to the *full* generalized Hecke eigenspace of full arithmetic group cohomology $H^*(\Gamma_m, V_\rho)$ at deep principal congruence level $p^{m_w}$ via regular-slope multiplicity one and parabolic boundary elimination.

- **Kostant Balanced Parabolic Induction Statements `BalancedStepOfParabolic` and `BalancedStepOfKostant`** (`ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.InductionStatements:6`, `ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.InductionStatements:8`):
  Package the implication chain from Kostant's unipotent-radical Lie-algebra cohomology decomposition (`KosGlue`), graded polynomial resolutions (`PolResG`), and balanced Levi factor representations (`BalancedLeviFactors`) to the parabolic induction step `BalancedInductionStep` controlling boundary Eisenstein / parabolic generalized eigenspaces.

---

## 3. The main theorems

1. **Unconditional Proof of `Line` and `Betti` (`ThetaMeasures.line_holds` and `ThetaMeasures.betti_holds`)** (`ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Main:16`, `ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Main:18`):
   - `line_holds : Line` (`line 16`);
   - `betti_holds : Betti` (`line 18`).

2. **Central-Splitting Generalized-Eigenspace Halving (`generalisedEigenspaceBound_of_double` and `bettiEigenspaceDoubling_holds`)** (`ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.GeneralisedEigenspaceDoubling:43`, `ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.GeneralisedEigenspaceDoubling:115`):
   If two graded $T$-modules $H^\bullet, W^\bullet$ satisfy $H^0 \simeq_T W^0$ and $H^{k+1} \simeq_T W^{k+1} \oplus W^k$ for all $k \ge 0$, then a total generalized-eigenspace dimension bound $\le 2 B$ on $H^\bullet$ implies the halved bound $\le B$ on $W^\bullet$.

3. **Multiplicity One for Regular-Slope Harmonic Intertwiners (`rank_ordinaryIntertwiners_le_one` and `classLine2_holds`)** (`ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.OrdinaryMultiplicityOne:40`, `ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.OrdinaryMultiplicityOne:95`):
   For an irreducible cuspidal representation $Z_s$ with archimedean component $X$ and regular $v$-adic slopes $v(x_{w, 0}) < \dots < v(x_{w, n})$ at all $w \mid p$, the space of regular-slope level-$p^m$ harmonic intertwiners $\operatorname{PTx}(u, Z_s, X, K(p^m), p, m, x)$ has $\mathbb{C}$-dimension $\le 1$.

4. **Kostant Balanced Parabolic Step (`balancedStepOfKostant_holds`) and Archimedean Infinitesimal-Character Uniqueness (`inf_twist`, `inf_uniq`)** (`ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.Main:6`, `ArtinConjecture.AllFieldsProofs.AutomorphicForms.ClozelConjugation.InfinitesimalCharacterUniqueness:64`, `ArtinConjecture.AllFieldsProofs.AutomorphicForms.ClozelConjugation.InfinitesimalCharacterUniqueness:81`):
   - `balancedStepOfKostant_holds : BalancedStepOfKostant` (`Main:6`);
   - Twisting a cusp form $\psi \in P.\mathrm{fin}$ by $|\det|_{\mathbb{A}_K}^s$ ($s \in \mathbb{R}$) shifts every archimedean infinitesimal character multiset $P.\mathrm{inf}(\tau)$ by $+s$ (`inf_twist`, `line 64`), and any nonzero function $\varphi \neq 0$ has at most one infinitesimal-character multiset at $\tau$ (`inf_uniq`, `line 81`).

---

## 4. The proofs, worked through

### Proof 1: From `2^{|\mathrm{CP}(E)| \cdot N}` Lattice Harmonic Forms to `2^{\ell_0(E, N)}` Adelic Generalized Eigenclasses (`BettiBound`, `HarmonicCochains`)

*Conceptual idea.* Over a totally complex field $E$ with $r_2 = |\mathrm{CP}(E)| = [E:\mathbb{Q}]/2$ complex places, the full reductive group $\mathrm{GL}_N(\mathbb{C})^{r_2}$ modulo its maximal compact $U(N)^{r_2}$ and split center $\mathbb{R}_{>0}$ has exterior torus rank $r_2 N$ *before* dividing out the global split center (or $r_2 N - 1$, vs. $r_2(N-1) = \ell_0(E, N)$ on each fixed-central-character slice once normalized). In `GeneralisedEigenspaceDoubling`, comparing arithmetic lattice cohomology $H^\bullet(\Gamma)$ (`latticeCoefficientCohomology`, which retains an extra degree-$1$ central exterior generator so $H^{k+1} \simeq W^{k+1} \oplus W^k$) against normalized adelic `coefficientCohomology` $W^\bullet$ *doubles* every independent class in $W^k$ into both $H^k$ and $H^{k+1}$! Meanwhile, on $H^\bullet(\Gamma)$, harmonic-form representation (`bettiHarmonicHecke_holds`) embeds generalized Hecke eigenclasses into harmonic cochains `Y3x`, where archimedean $(\mathfrak{g}, K_\infty)$-cohomology contributes dimension $\le 2^{r_2 N} = 2 \cdot 2^{\ell_0(E, N)}$ (`two_mul_pow`, `classExp2_holds`, `classCo_holds`) and the finite-adelic factor at level $K(p^m)$ contributes multiplicity $\le 1$ by regular-slope local contraction (`Line` $\to$ `rank_ordinaryIntertwiners_le_one`). Dividing $2 \cdot 2^{\ell_0(E, N)}$ by $2$ via `generalisedEigenspaceBound_of_double` recovers $\sum_k n_k \le 2^{\ell_0(E, N)}$!

*Step-by-step derivation:*
1. **Halving via $H^{k+1} \simeq W^{k+1} \oplus W^k$ (`GeneralisedEigenspaceDoubling:43-118`):** Given independent families $F_k : \mathrm{Fin}(M_k) \to \operatorname{gEig}(W^k, \theta)$ supported on $k < K$ (`M_K = 0`), define $g_0 = e_0^{-1} \circ F_0$ (`mm 0 = M_0`) and $g_{j+1} = e_j^{-1} \circ ((F_{j+1}, 0) \mathbin{+\!\!+} (0, F_j))$ (`mm (j+1) = M_{j+1} + M_j`, `lines 60-62`). Because $e_j^{-1}$ is $T$-linear and injective, each $g_k$ is $\mathbb{C}$-linearly independent in $\operatorname{gEig}(H^k, \theta)$ (`gEig_map`, `indepC_append`, `indepC_map`, `lines 64-78`). Applying the $2B$-bound on $H^\bullet$ over `range (K + 1)` yields
   $$M_0 + \sum_{j=0}^{K-1} (M_{j+1} + M_j) \;=\; 2 \sum_{k=0}^{K-1} M_k + M_K \;=\; 2 \sum_{k \in s} n_k \;\le\; 2 B \implies \sum_{k \in s} n_k \;\le\; B \quad (\text{lines } 79\text{--}90).$$
   In `core` (`lines 94-112`), `ArchimedeanStandardDatum.cohN_holds` supplies the central splitting isomorphisms $e_0, e_1$ between `latticeCoefficientCohomology` and `coefficientCohomology`.
2. **Regular-slope local multiplicity one on harmonic intertwiners (`OrdinaryMultiplicityOne:40-86`):** Given $(u, Z_s, X)$ and level $m$ supported on the finite set $P_p = \{w \in \mathtt{Pl}(E) : w \mid p\}$ (`above_finite`, `line 17`), `exists_dat` (`line 46`) extracts a distinguished archimedean test vector $u_0$ and an irreducible finite-dimensional local principal-congruence invariant module $P$ such that evaluation $f(T) := T(u_0)$ is *injective* on intertwiners $T \in \operatorname{PTx}$ (`hmem`, `lines 58-61`). Twisting the slope parameters $x_{w, i}$ by the half-exponent norm factor $q_w^{-\mathrm{ex}/2}$ (`qh`, `twist`, `lines 24-36`) preserves strict monotonicity $v(x'_{w,0}) < \dots < v(x'_{w,n})$ because $v(q_w^{-\mathrm{ex}/2}) > 0$ (`lines 53-57`), and maps $f(\operatorname{PTx})$ into the regular-slope generalized eigenspace of $P$, whose dimension is $\le 1$ by `line_bound` (`line_holds`, built in `BettiBound.Main:16` from `HeckeAlgebras.OrdinaryLine.{CommonEigenvector,StableSpan,Contraction}`).
3. **Top-level Betti assembly (`BettiBound.Reduction:16-45`, `HarmonicCochains.Main:8-18`):** `two_mul_pow` (`Reduction:16`) checks $2 \cdot 2^{\operatorname{lz}(E, n+1)} = 2^{|\mathrm{CP}(E)|(n+1)}$ since $\operatorname{lz}(E, n+1) = |\mathrm{CP}(E)|(n+1) - 1$? Wait: look closely at line `17` of `Reduction.lean`:
   $$2 \cdot 2^{\operatorname{lz}(E, n+1)} = 2^{|\mathrm{CP}(E)| \cdot (n + 1)} \implies \operatorname{lz}(E, n+1) = |\mathrm{CP}(E)| \cdot (n + 1) - 1!$$
   (**Flag on Lean definition vs. summary notation:** `Reduction:17` proves $2 \cdot 2^{\operatorname{lz}(E, n+1)} = 2^{|\mathrm{CP}(E)|(n+1)}$, so `AutomorphicCohomology.lz E N` is literally $|\mathrm{CP}(E)| \cdot N - 1 = \frac{1}{2}[E:\mathbb{Q}] N - 1$, the exterior rank of $(\mathrm{GL}_N(\mathbb{C})^{r_2} / U(N)^{r_2} \cdot \mathbb{R}_{>0})$'s maximal split real torus!) In `classOf2_holds` (`HarmonicCochains.Main:8-18`), total dimension on `Y3x` is bounded by $(\text{archimedean factor } \le 2^{|\mathrm{CP}(E)|(n+1)}) \times (\text{ordinary intertwiner rank } \le 1) = 2 \cdot 2^{\operatorname{lz}(E, n+1)}$, and `bettiEigenspaceDoubling_holds` (`Reduction:34`) halves this to $2^{\operatorname{lz}(E, n+1)}$.

---

### Proof 2: Infinitesimal Character Twist and Root Uniqueness (`InfinitesimalCharacterUniqueness`)

*Step-by-step derivation (`ArtinConjecture.AllFieldsProofs.AutomorphicForms.ClozelConjugation.InfinitesimalCharacterUniqueness:12-93`):*
1. **Adelic determinant norm comparison (`abs_det_eq_idele_norm_det`, `lines 12-38`):** Splits infinite places of $K$ into real (`RP K`, multiplicity $1$) and complex (`CP K`, multiplicity $2$, `Fintype.prod_subtype_mul_prod_subtype`) plus finite places to equate $|\det g|_{\mathbb{A}_K}$ across the two adelic $\mathrm{GL}_n$ models $G(K, n)$ and $\mathrm{GK}(K, n)$.
2. **Norm-twist preservation of $K_\infty$-finiteness and infinitesimal shift (`mem_fin_twAbs`, `inf_twist`, `lines 46-68`):** Because every element $k$ of the standard maximal compact subgroup has $|\det k|_{\mathbb{A}_K} = 1$ (`k1`, `line 54`), right $K$-translates of $|\det|^s \psi$ span the exact image of the $K$-span of $\psi$ under multiplication by $|\det|^s$, preserving finite-dimensionality (`lines 49-59`) and shifting the Harish-Chandra infinitesimal character multiset by $+s$ (`inf_twist`, `lines 64-68`).
3. **Uniqueness (`infAt_uniq`, `inf_uniq`, `lines 70-93`):** If $\varphi(g) \neq 0$ and $\varphi$ satisfies the central/Casimir polynomial eigenvalue equation for both multisets $l$ and $l'$, cancelling $\varphi(g) \neq 0$ equates the monic polynomials $\prod_{x \in l} (X + x) = \prod_{x \in l'} (X + x)$ for all $u \in \mathbb{C}$, so `Polynomial.roots_multiset_prod_X_sub_C` yields $l = l'$.

---

## 5. What we learn

1. **Exact exterior-rank identification `lz E N = ([E : Q]/2) * N - 1` and central-torus doubling (`Reduction:16`, `GeneralisedEigenspaceDoubling:43`).** Reading `BettiBound/Reduction.lean:16-22` uncovers an exact definition subtlety: for $\mathrm{GL}_N$ over a totally complex field $E$ with $r_2 = [E:\mathbb{Q}]/2$ complex places, each $\mathrm{GL}_N(\mathbb{C}) / U(N)$ has split real Cartan dimension $N$, so quotienting only by the *single* global rational split center $\mathbb{R}_{>0}$ leaves exterior torus rank $\operatorname{lz}(E, N) = r_2 N - 1$ (giving $2^{r_2 N - 1}$, half of the unnormalized $2^{r_2 N}$). `GeneralisedEigenspaceDoubling` extracts that factor of $1/2$ purely algebraically from the short-exact/direct-sum Kunneth splitting $H^{k+1} \simeq W^{k+1} \oplus W^k$ on generalized eigenspaces.
2. **Regular $p$-adic slope contraction controls *generalized* eigenspaces without semisimplicity (`Statement:10`, `OrdinaryMultiplicityOne:40`).** Even before knowing that Hecke algebras act semisimply on $H^*(\Gamma_m, V_\rho)$, strict non-archimedean valuation separation $v(x_{w,0}) < \dots < v(x_{w,N-1})$ forces the intersection of *generalized* $U_p$-eigenspaces inside principal-congruence invariants of an irreducible local factor to have dimension $\le 1$ (`Line`), immediately bounding the generalized Betti multiplicity globally.

---

## 6. Human sources

- L. Clozel, *Motifs et formes automorphes: applications du principe de fonctorialite*, in *Automorphic Forms, Shimura Varieties, and $L$-Functions, Vol. I (Ann Arbor, MI, 1988)*, Perspectives in Mathematics, Vol. 10, Academic Press, Boston, MA, 1990, pp. 77-159.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, Second Edition, Mathematical Surveys and Monographs, Vol. 67, American Mathematical Society, Providence, RI, 2000.
- B. Kostant, *Lie algebra cohomology and the generalized Borel-Weil theorem*, Annals of Mathematics (2) 74 (1961), no. 2, pp. 329-387.
- J. Franke, *Harmonic analysis in weighted $L_2$-spaces*, Annales Scientifiques de l'Ecole Normale Superieure (4) 31 (1998), no. 2, pp. 181-279; and H. Hida, *Nearly ordinary Hecke algebras and Galois representations of several variables*, American Journal of Mathematics 116 (1994) / *Control theorems* (1998).

*Notes on attribution and novelty:*
- Cuspidal $(\mathfrak{g}, K_\infty)$-cohomology dimension $2^{r_2 N}$ (or $2^{r_2 N - 1}$ modulo $\mathbb{R}_{>0}$) for cohomological representations of $\mathrm{GL}_N$ over totally complex number fields and algebraic norm-twist rationality follow Clozel (1990, Section 3.5) and Borel and Wallach (2000, Chapters II-III).
- Parabolic unipotent-radical Lie-algebra cohomology decomposition (`BalancedParabolicStep`, `KosGlue`) formalizes Kostant's theorem (Kostant 1961, Theorem 5.14) coupled with harmonic/Eisenstein cohomology control (cf. Franke 1998), while regular-slope $U_p$ generalized-eigenspace multiplicity one (`Line`) refines ordinary/finite-slope Jacquet-module multiplicity one (Hida).

---
