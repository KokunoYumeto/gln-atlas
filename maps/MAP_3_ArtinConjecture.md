# Topic Map: `ArtinConjecture` (`constantterm/gln`)

AI-written mathematical map by Claude Opus 5.5 (Anthropic) at effort high and Gemini 4 Carbon at high effort. Generated.

**Scope:** Top-level folder `ArtinConjecture` of `constantterm/gln` at commit `2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474` (`103` topics, `24,666` files, `2,819,112` lines in `index/topics.tsv`). This document maps the definitions, theorem statements, and proof routes of the library assuming kernel validity; it does not perform an independent Lean kernel check. The library has no module docstrings in this folder: every description below is read from statements and definitions with `tools/show.py` and from the import graph, not from file names.

## 1. What the folder proves

The folder proves the strong Artin conjecture, automorphic induction and base change for $\mathrm{GL}_n$ over every number field, in three widening stages, each with a `Head` statement.

**Stage 1, fields Galois over $\mathbb{Q}$** (`ArtinGalois.Head.Main`, `ArtinConjecture.GaloisFields.Statements.MainTheorems.ArtinDedekind:15`). The conjunction of
- `LocalCorrespondence.LLC`: a local Langlands correspondence exists (Challenge definitions);
- `ArtinAll`: for every Galois extension $L/F$ of number fields and every continuous irreducible $\rho:\mathrm{Gal}(L/F)\to\mathrm{GL}_N(\mathbb{C})$ with $\rho\neq 1$ there is an entire $\Lambda:\mathbb{C}\to\mathbb{C}$ with $\Lambda(s)=\prod_{v}\det\bigl(1-\rho(\mathrm{Frob}_v)\,|\,V^{I_v}\cdot \mathrm{N}v^{-s}\bigr)^{-1}$ for $\operatorname{Re}s>1$ (`ArtinSatoTate.IsArtinLFunction`: the Euler product over the finite places only). Since the archimedean $\Gamma$-factors have no zeros, this is Artin's holomorphy conjecture as classically stated;
- `DedekindAll`: for every extension $K/F$ of number fields $\zeta_K/\zeta_F$ extends to an entire function (Dedekind's conjecture);
- for all local Langlands data $(a,\varepsilon,\mathrm{rec})$: `WellDefined rec`, `StrongArtin` over every $F$ Galois over $\mathbb{Q}$, and automorphic induction and base change between fields $F\subseteq K$ both Galois over $\mathbb{Q}$.

**Stage 2, soluble layers** (`ArtinSoluble.Main.Wide.Head`, `ArtinConjecture.SolubleLayers.Main.Layers.Statement`). The same three clauses for every number field $F$ that is a *layer*: there are a totally real $F_0$ and a number field $N\supseteq F$ Galois over $F_0$ with $\mathrm{Gal}(N/F)$ soluble (`Main.Wide.IsLayer`). Both heads together are `ArtinSoluble.L.heads` (`ArtinConjecture.SolubleLayers.Complements.LinearMethod.MainTheorems:13`), proved by "the linear method" (`Main.Wide.heads` applied to partner data `Partner.A`, `Partner.B_linear`).

**Stage 3, every number field** (`ArtinAllFields.EF.Head`, `ArtinConjecture.AllFields.EveryField.Statement`). For all $(a,\varepsilon,\mathrm{rec})$ with `IsLocalLanglandsData` and every number field $F$:
1. (`AutomorphicRepresentation.StrongArtin`) for every $N>0$ and every continuous $\rho:\mathrm{Gal}(\overline F/F)\to\mathrm{GL}_N(\mathbb{C})$ with no invariant subspace other than $0$ and $\mathbb{C}^N$ there are a cuspidal unitary automorphic representation $\pi$ of $\mathrm{GL}_N(\mathbb{A}_F)$ and a family $\varphi=(\varphi_v)_v$ of local parameters with $\pi_v\leftrightarrow\varphi_v$ under $\mathrm{rec}$ at every place (`Rep.Rec`) and $\varphi\sim\rho$ (`Fam.Gal`): at every finite $v$ the monodromy of $\varphi_v$ is $0$ and $\varphi_v$ is conjugate to $\rho|_{W_{F_v}}$, and at every archimedean place $\varphi_v$ is conjugate to $\rho$ restricted to the Weil group. This is the strong Artin conjecture with local–global compatibility at all places;
2. (`AutomorphicRepresentation.Induction`) for every extension $K/F$ and every cuspidal $\pi$ of $\mathrm{GL}_n(\mathbb{A}_K)$ with central exponent $x$, the induced family $\operatorname{Ind}_K^F\varphi_\pi$ of rank $n[K:F]$ is the parameter family of an isobaric automorphic representation of $\mathrm{GL}_{n[K:F]}(\mathbb{A}_F)$ all of whose exponents equal $x$ (`Automorphic rec M`: an isobaric sum $\boxplus\sigma_i[x_i]$ with $x_i\in\{x\}$, decreasing, and an irreducible subquotient $P$ of the induced representation whose parameters match);
3. (`AutomorphicRepresentation.BaseChange`) the same for the restricted family $\varphi_\pi|_K$ of a cuspidal $\pi$ of $\mathrm{GL}_n(\mathbb{A}_F)$: base change to $K$.

The theorem `ArtinAllFields.EF.heads : ArtinGalois.Head.Main ∧ EF.Head` (`ArtinConjecture.AllFields.EveryField.Main:19`) is the folder's main result. Its proof (`main_theorems_of_automorphyLifting_input`, `...EveryField.Assembly:5`; `Top.main`, `...Assembly.Main:6`) takes Stage 1–2 from `ArtinSoluble.L.heads` and gets Stage 3 from a statement `Proportion` (`...Assembly.Statement`): for every number field $K_0$ and finite set $Z$ of primes, for all large primes $p$ there are a CM field $k$, an abelian extension $k'/\mathbb{Q}$ and a field-tower setting with $K_0k'$ on top in which the primes of $Z$ are unramified with residue degrees dividing $\operatorname{ord}(\ell \bmod p)$. `Proportion` is proved from an automorphy-lifting input for every prime $p$ (`EveryFieldAutomorphy.Input p` = an `AutomorphyCriterion` and `Supports` for a choice $\Phi$ of supports), which in turn rests on `Ordinary` (`...OrdinaryHypotheses:15`): for every odd $p$ and imaginary quadratic field $E$ in which the data split, a Kronecker class family with a patched Hecke module theory satisfying an *Eisenstein divisor theorem*. The method is $p$-adic: an Artin representation is seen at many primes $p$, and automorphy of $(n+1)$-dimensional $p$-adic representations is propagated from rank $n$ by Eisenstein congruences, Katz's $p$-adic $L$-functions of CM fields and a rank-one Iwasawa main conjecture (`MainConjecture`, `BlockStep`, `RankInduction`), patched complexes (`PatchedComplexes`) and $p$-adic analytic continuation (`Analysis`); varying $p$ over a set of primes of positive proportion removes the auxiliary choices (`Assembly.VaryingPrime`).

## 2. How the folder is divided

| part | topics | lines | namespace | role |
|---|---:|---:|---|---|
| `GaloisFields` | 33 | 1,250,000 (about) | `ArtinGalois`, `ArtinGaloisProofs` | Stage 1: definitions of all statements (`Statements`), the trace formula, $p$-adic and real groups, Hecke algebras, families, $L$-functions |
| `SolubleLayers` | 16 | 555,000 (about) | `ArtinSoluble` | Stage 2: the linear method, the character main conjecture, zeta cocycles, Fitting ideals, Selmer groups |
| `AllFields` | 18 | 600,000 (about) | `ArtinAllFields` | Stage 3: `EveryField` and the complexes, Eisenstein divisors, $\Gamma$-spaces, patched complexes it uses |
| `AllFieldsProofs` | 36 | 560,000 (about) | `ArtinAllFieldsProofs`, `ArtinAllFieldsLemmas` | lemmas for Stage 3: rank induction, block steps, crystalline lifting, base change, potential diagonalizability |

Imports out of the folder (edges): `Functoriality.SmallRank` 2,181, `Mathlib` 1,057 (plus subfolders), `ForMathlib.Compatibility` 1,020, `Reciprocity.RegularWeight` 616, `Functoriality.Statements` 185, `AlgebraicGeometry.CurvesAndAbelianSchemes` 28.

## 3. How the folder feeds the 29 theorems

The rest of the library imports exactly nine modules of the folder (`imports.tsv`):
- **Exit EF.** `Reciprocity.AllWeights.AutomorphicForms.Transfers.{EveryField, EveryPlace, Exact, StrongArtin}` import `ArtinConjecture.AllFields.EveryField.Main`, and `...Transfers.{InductionBaseChangeTensor, StrongArtinConditional}` import `...EveryField.Statement`. They turn `ArtinAllFields.EF.heads.2` into `ReciprocityAllWeights.exactInductionAndTransfers_holds`, `ReciprocityAllWeights.exact` (exact transfers, `GeneralLinearForms.Transfers.Exact`), `ReciprocityAllWeights.everyEnd` (`AutomorphicRepresentation.TransfersOverAllFields.End`) and `strongArtin_induction_baseChange_forall_numberField`, which `Results.Fronts.TransfersAndConsequences` and `ReciprocityAllWeights.MainTheorems₅` (reciprocity over every field, semisimplicity) use.
- **Exit Layers.** `Functoriality.ClassesOfFields.{Main, Statement}` import `ArtinConjecture.SolubleLayers.Main.Layers.{GaloisTheory, Statement}`: the class of layers is closed under the operations needed by `ArtinSoluble.H.Cls` (theorem `ArtinSoluble.H.layers`), giving `FunctorialityForLayers`.
- **Exit Chow.** `Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Chow` imports `ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus.Chow.Part04` (theta functions on polarised complex tori, `ArtinSoluble.ThetaChow`), for Chow's theorem for complex tori.

A textual upward trace from the declarations of these importers (qualified names, and names without their first namespace or with a distinctive last component, through 13 rounds) reaches 23 of the theorems of `Results.Main`/`Results.Beyond`, from Exit EF and from Exit Layers alike: `words`, `cusp_forms_are_covers`, `ramanujan_selberg`, `riemann_hypothesis_standard_and_pairs`, `base_change_induction_strong_artin`, `purity_and_riemann_hypothesis`, `eigenvalue_one_quarter_implies_artin`, `cusp_forms_equiv_irreducible_representations`, `functoriality_all_representations`, `galois_to_automorphic`, `riemann_hypothesis_automorphic_and_sato_tate`, `automorphic_to_galois`, `arithmetic_representations_de_rham`, `weight_monodromy_theorem`, `artin_type_implies_artin`, `weights_zero_one_iff_abelian_varieties`, `hasse_weil_smooth_proper`, `section_conjecture_theorem`, and the bundles `ramanujan`, `riemannForMotives`, `automorphyOfMotives`, `grandRiemann`, `eigenvalueOneQuarter`. Not reached: `p_curvature_theorem`, `arthurForm`, `genericTempered`. From Exit Chow the trace reaches no theorem of `Results`; only the module-level import closures of `weights_zero_one_iff_abelian_varieties` and `section_conjecture_theorem` contain it. The trace is textual: it misses uses through `open` with short names and through dot notation, so a missing theorem is not proof of independence, and a reached one may be reached through a shared hub rather than through Artin's conjecture itself.

Inside the folder a textual declaration graph (identifiers resolved against qualified names of the folder, restricted to modules the using module imports) reaches 205,309 of the 242,040 declarations from Exit EF; every one of the 103 topics has declarations on that route. Instances and `simp` lemmas used implicitly are invisible to this graph, so the unreached remainder is an upper bound for dead code, not a measure of it. The per-topic counts are given in each section ("reach").

## 4. The topics

Each section: what the topic builds; main objects (Lean definition, place, comparison with the classical notion); main theorems (statement in LaTeX after reading its definitions); links (import edges out of and into the topic, from `imports.tsv`; textual declaration reach); Results fed. In "links", `Txxx` names topics of `topics.tsv`.

### 4.1 `ArtinConjecture.AllFields` (18 topics, 4,579 files, 603,796 lines)

`AllFields` carries out Stage 3 (namespace `ArtinAllFields`), proving `ArtinAllFields.EF.Head` over every number field from Stage 1–2 (`SolubleLayers`) together with an odd-prime $p$-adic automorphy-lifting tower over imaginary quadratic and CM fields. Its 18 topics split into the top-level driver `EveryField` (`T011`, 302,246 lines) and 17 supporting topics constructing ordinary adelic complexes and Katz measures (`T081`), cyclic base-change sheet control (`T149`), the Eisenstein divisor continuation (`T096`), $\Gamma$-space and sphere-spectrum equivariant towers (`T123`, `T108`), ultraproduct-patched complexes (`T125`), Galois deformation points, chains, lifts, rigid and character spaces, monodromy, Iwahori level, rank-one theories, Selmer modules, and the ordinary assembly (`T335`).

#### T011 `ArtinConjecture.AllFields.EveryField` (2,411 files, 302,246 lines, 31,196 declarations)

**What it builds.** This is the apex topic of `ArtinConjecture` and its main exit (`EveryField.Main` and `EveryField.Statement`, imported directly by six `Reciprocity.AllWeights.AutomorphicForms.Transfers.*` modules). Its twelve subfolders divide Stage 3 into:
- `RankInduction` (56,298 lines) and `BlockStep` (8,421 lines): inductive propagation of automorphy and purity along $(2b+1)$-step block decompositions (`Cut`, `IsSeg`, `LadderSegmentFamilies`) and parameter-swap DVRs (`ComplexChoices.Exchange`, `BlockStep₂.Step.drops`);
- `Operators` (46,042 lines) and `MainConjecture` (40,434 lines): straight and curved Euler/Katz test cycles, $\kappa$-symmetry, the rank-one CM Iwasawa main conjecture (`MC.RankOneMainConjecture.isSelmer`), and divisibility/similarity between sheet Hecke eigenvalues $\Theta(T)$ and the $p$-adic $\Xi$-element attached to a universal solution representation (`MC.FieldChoices.main`);
- `LocalAtP` (37,619 lines), `Companions` (5,760 lines), and `ParallelLoci` (3,071 lines): auxiliary field extensions (`AuxiliaryFields.exists_seeds`) supplying inert/split primes and wild local characters, Hodge-type weight conditions $h_i = \kappa(b-i)$ at wild primes above $p$, ordinary Kronecker inputs (`EF.ordinary`), and critical points on parallel loci (`Choice.critAt`);
- `PatchedComplexes` (36,142 lines), `Analysis` (28,190 lines), and `Compressions` (17,509 lines): patched Hecke modules with metaplectic weight blocks, Iwahori–Hecke operators, $p$-adic Runge/Riesz/three-circles continuation across character tori (`An.Torus`), and compression of operator forms to measures (`FormsAreMeasures.faces`);
- `Automorphy` (21,089 lines) and `Assembly` (1,175 lines): deduction of the prime-proportion field-tower supply `Proportion` from the per-prime lifting package `EveryFieldAutomorphy.Input p` (`Automorphy.Proportion.proportion`), weak automorphic induction to $\mathbb{Q}$ by varying the auxiliary prime $p$ over infinitely many primes to kill ambiguity on finite place sets (`Top.Vary.main`), and upgrade to exact strong Artin, automorphic induction, and base change over all number fields (`Top.head`, `EF.heads`).

**Main objects.**
- `ArtinAllFields.EF.Head` (`ArtinConjecture.AllFields.EveryField.Statement:3`): the `Prop` asserting that for every local Langlands datum $(a,\varepsilon,\mathrm{rec})$ satisfying `LocalCorrespondence.IsLocalLanglandsData a ε rec` and every number field $F$, `AutomorphicRepresentation.StrongArtin F rec (fun _ _ => True)` holds, and for every finite extension $K/F$ both `AutomorphicRepresentation.Induction F rec (AutomorphicRepresentation.Automorphic rec ArtinGalois.Head.M) K` and `AutomorphicRepresentation.BaseChange F rec (AutomorphicRepresentation.Automorphic rec ArtinGalois.Head.M) K` hold. *Comparison:* matches the classical strong Artin conjecture for $\mathrm{GL}_N(\mathbb{C})$ over an arbitrary number field $F$ (with local–global compatibility at all finite and archimedean places, monodromy $N=0$ at every finite place) together with Arthur–Clozel style automorphic induction and base change between arbitrary number fields $K/F$ (without solvable or cyclic restrictions on $K/F$).
- `ArtinAllFields.EF.Const` and `ArtinAllFields.EF.Setting` (`...EveryField.FieldsWeightsLevels:9, 38`): `Const p` packages a base datum `B : ArtinSoluble.L.Base p`, an imaginary quadratic limit field `E : ImagQuad p`, an integer $b \ge 2$ with $N = 2b+1$ prime, a weight gap $\kappa > 0$ divisible by $2(p^2-1)$ defining regular arithmetic weights $h(i) = \kappa(b-i)$ for $i \in \{0,\dots,2b\}$, a surjective sign homomorphism $\mathrm{sgn} : \mathbb{G}_p \to (\mathrm{Fin}\,3 \to \mathbb{Z}^\times)$ trivial on local decomposition groups, and a $p$-power exponent $a \ge 1$. `Setting p` extends `Const p` by limit subfields $K \le k = F \cap E \le L_0 \le E$ inside $\mathbb{G}_p$ with prime-to-$p$ relative index $[F : L_0 \cap F]$, cyclotomic congruence $\varepsilon_p(g) \equiv 1 \pmod{p^a}$ cutting out $K$ inside $L_0$, and local degree $\dim_{\mathbb{Q}_p} \mathcal{K}(g) \ge 100(3(2b+1))^4$ at primes above $p$. *Comparison:* new library-specific tower package tailoring CM fields, wild local degrees at $p$, and regular parallel weight spacing for rank-$(2b+1)$ automorphy lifting.
- `ArtinAllFields.EF.Ordinary` (`...EveryField.OrdinaryHypotheses:15`): the `Prop` asserting that for every odd prime $p$ and every `E : ImagQuad p`, there exists an ordinary theory structure `OrdTh` over the Witt ring `Z.K.Witt p` bundling a standard Kronecker class family $\kappa$, its patched module theory `Th`, realness `IsReal (Pat.real κ) Th`, and `Th.EisensteinDivisorTheorem`. *Comparison:* new axiomatic interface linking the ordinary Kronecker/Eisenstein patched-module machine (`T081`, `T096`, `T125`, `T335`) to `EveryField`.
- `ArtinAllFields.EF.EveryFieldAutomorphy.AutomorphyCriterion`, `Supports`, and `Input` (`...EveryField.Automorphy.Statement:14, 22, 26`): for a support assignment $\Phi(D,S)$, `AutomorphyCriterion Φ` states that whenever $D$ has $a=1$, $p < N$, and satisfies `Guards D T T'`, there exist a further setting $D'$, a level class $A$, and frequently many deep levels $S$ admitting a finite extension $E_0/\mathbb{Q}_p$ and critical point data `CritAt D' S E₀ (Φ D' S) U z`; `Supports Φ` states that for $2(p^2-1) \mid w_1$ and all sufficiently deep levels $S$, $\Phi(D,S)$ is closed and satisfies classicality control `Classical'` implying $p$-adic automorphy `Aut D`; `Input p` asserts $\exists \Phi$, `AutomorphyCriterion Φ ∧ Supports Φ`. *Comparison:* new $p$-adic eigenvariety/patching classicality criterion replacing a single $R=\mathbb{T}$ theorem by cofinal critical points across auxiliary settings $D'$.
- `ArtinAllFields.EF.HypAt` and `ArtinAllFields.EF.Proportion` (`...EveryField.Assembly.Statement:3, 11`): `HypAt K₀ p Z` asserts the existence of a CM base field $k$, an abelian extension $k'/\mathbb{Q}$, and $L$ forming a `FieldTowers.Setting k k' L (K₀ ⊔ k')` such that every prime $\ell \in Z$ is unramified in $k'$ with inertia degree dividing $\operatorname{ord}((\ell \bmod p) \in (\mathbb{Z}/p\mathbb{Z})^\times)$ and the automorphic transfer hypothesis `H'` holds along $k \le K_0 k'$; `Proportion` asserts that for every number field $K_0$ and finite set $Z$, `HypAt K₀ p Z` holds for all sufficiently large primes $p$. *Comparison:* new bridge statement turning $p$-adic automorphy lifting into an infinite supply of linearly disjoint abelian twists over $\mathbb{Q}$ with controlled Frobenius orders at any finite set of primes.

**Main theorems.**
- `ArtinAllFields.EF.ordinary` (`ArtinConjecture.AllFields.EveryField.ParallelLoci.Ordinary:7`):
  $$\forall\, p \text{ prime},\; p \neq 2,\; \forall\, E \in \mathrm{ImagQuad}(p),\quad \mathrm{Nonempty}\bigl(\mathrm{OrdTh}(p, E, \mathrm{Witt}_p)\bigr),$$
  discharging the `Ordinary` hypothesis from `Zeta.ZetaKatzMeasure.exists_kroneckerClassFamily`, `Top.isReal`, and `Top.partIII`.
- `ArtinAllFields.EF.input` (`ArtinConjecture.AllFields.EveryField.Main:10`): assuming `ord : Ordinary`, for every prime $p$,
  $$\mathrm{EveryFieldAutomorphy.Input}(p)$$
  holds, combining `EveryFieldAutomorphy.supports` on analytic blocks `An.Block D (𝔫 D)` with `LocalAtP.AuxiliaryFields.exists_seeds` and `ParallelLoci.Choice.critAt` (using $p \ge 7$ from `D.B.seven_le` inside `Setting p`).
- `ArtinAllFields.EF.MC.RankOneMainConjecture.isSelmer` (`...EveryField.Operators.RankOneMainConjecture.MainConjecture:9`) and `ArtinAllFields.EF.MC.FieldChoices.main` (`...EveryField.MainConjecture.Main:21`): `isSelmer` proves the rank-one Selmer/interpolation relation `IsSelmer` for the trivial representation over $F/E$ in scalar rings $W$; `FieldChoices.main` proves that for $n > 0$ and all sufficiently deep levels $S$ in `high A`, any local homomorphism $s : \mathcal{U}(\mathcal{O}_W, D.K, n) \to R$ lifting along the parallel locus whose sheet eigenvalue system is $\Theta$ satisfies, for all $T \ge \mathfrak{o}.X \sqcup S$, the similarity relation `Sim (tameKer ...) (Θ T) (Xi ... (solRep s) T)` between the Hecke sheet eigenvalue $\Theta(T)$ and the $p$-adic $\Xi$-element of the $(n+1)$-dimensional representation `solRep s`.
- `ArtinAllFields.EF.EveryFieldAutomorphy.proportion` (`...EveryField.Automorphy.Proportion:14`) and `ArtinAllFields.EF.Top.Vary.main` (`...EveryField.Assembly.VaryingPrime:77`): `proportion` deduces `Proportion` from $\forall p,\, \mathrm{Input}(p)$ by embedding the normal closure $M$ of $K_0/\mathbb{Q}$ into a setting with odd prime rank $N = 2b+1 > p$ and counting potentially diagonalizable lifts; `Vary.main` takes `Proportion`, `UnramifiedParameterMatch`, and `FieldTowers.A01'` and proves that for every number field $K$ and spherical cusp form datum $\sigma$ on $K$ admitting tower base changes, there exists a real isobaric sum $S$ over $\mathbb{Q}$ weakly inducing $\sigma$ (`WeakInd σ S`).
- `ArtinAllFields.EF.Top.main` (`...EveryField.Assembly.Main:6`) and `ArtinAllFields.EF.heads` (`...EveryField.Main:19`): `Top.main` proves $\mathrm{Proportion} \Rightarrow \mathrm{EF.Head}$ via `Vary.main` and `Top.head`; `EF.heads` unconditionally proves
  $$\mathrm{ArtinGalois.Head.Main} \;\wedge\; \mathrm{ArtinAllFields.EF.Head},$$
  i.e., `LLC`, Artin's holomorphy conjecture `ArtinAll`, Dedekind's conjecture `DedekindAll`, and strong Artin, automorphic induction, and base change for $\mathrm{GL}_n$ over every number field $F$ and every finite extension $K/F$.

**Links.**
- *Imports out (edges):* `T081 AllFields.Complexes` (192), `T016 SolubleLayers.LinearMethod` (188), `T052 AllFieldsProofs.EveryField` (137), `T048 ForMathlib` (120), `T193 AllFields.GaloisPoints` (103), `T076 AllFieldsProofs.RankInduction` (84), `Mathlib` (75), `T221 SolubleLayers.Algebra` (71), `T449 AllFields.Monodromy` (66), `T146 SolubleLayers.SelmerGroups` (66), `T125 AllFields.PatchedComplexes` (62), `T120 AllFieldsProofs.BlockStep` (62), `T322 AllFields.RigidSpaces` (55), `T166 AllFieldsProofs.Analysis` (43), `T185 AllFieldsProofs.Operators` (39), `T227 AllFields.Chains` (31), `T096 AllFields.EisensteinDivisor` (24), `T070 SolubleLayers.CharacterMainConjecture` (20).
- *Imported by (edges):* inside `ArtinConjecture`, `T052 AllFieldsProofs.EveryField` (734), `T076 AllFieldsProofs.RankInduction` (463), `T166 AllFieldsProofs.Analysis` (126), `T185 AllFieldsProofs.Operators` (113), `T120 AllFieldsProofs.BlockStep` (89), `T388 AllFieldsProofs.RepresentationTheory` (15); outside `ArtinConjecture`, `Reciprocity.AllWeights.AutomorphicForms.Transfers.{EveryField, EveryPlace, Exact, StrongArtin, InductionBaseChangeTensor, StrongArtinConditional}` (6 edges — Exit EF).
- *Declaration reach:* 25,538 / 31,196 declarations reached from Exit EF (`2,134 / 2,409` modules with declarations).

**Results fed.** Primary exit of `ArtinConjecture` (Exit EF). Directly feeds `ReciprocityAllWeights.{strongArtin_induction_baseChange_forall_numberField, exactInductionAndTransfers_holds, everyEnd, exact}`, and through them 23 of the 29 `Results` theorems by textual declaration trace (18 of the 26 non-alias theorems by module import closure, foremost `base_change_induction_strong_artin`, `galois_to_automorphic`, `automorphic_to_galois`, `functoriality_all_representations`, `artin_type_implies_artin`, `riemann_hypothesis_standard_and_pairs`, `riemann_hypothesis_automorphic_and_sato_tate`, `ramanujan_selberg`, `cusp_forms_equiv_irreducible_representations`, `hasse_weil_smooth_proper`).

#### T108 `ArtinConjecture.AllFields.SphereSpectrum` (309 files, 38,903 lines, 4,578 declarations)

**What it builds.** Constructs equivariant stable operations and cyclic $p$-power towers on ultraproduct-patched chain complexes by transferring stable homotopy constructions from Segal $\Gamma$-spaces (`T123`) to diagrams of differential graded $\mathbb{F}_p$-modules and truncated Witt-vector group algebras. Its subfolders cover diagrams of $\mathbb{F}_p$-DG modules and stable lifts (`SphericalMaps` 3,970 lines, top-level files 1,427 lines), perfect characteristic-$p$ rings and truncated Witt quotients (`PerfectRings` 4,573 lines), Smith theory and Brauer quotients for cyclic $p$-group actions (`SmithTheory` 4,458 lines, `BrauerQuotient` 4,470 lines), Poincaré duality and spherical twists (`PoincareDuality` 3,105 lines, `SphereTwists` 2,805 lines), Eisenstein–Kronecker realizations (`EisensteinKronecker` 3,060 lines), and the patched limit over Iwasawa/Witt stages (`Patching` 5,018 lines, `PatchedLimit` 3,679 lines, `Towers` 299 lines). The proof equips any standard Kronecker class family $\kappa$ first with cyclic Galois-lift ladders (`Pat.KroneckerClassFamily.Std.hasLadders`) and then with the Witt-truncated trace-tower property `SphereSpectrum.HasTowers` required to verify `IsReal` and `EisensteinDivisorTheorem` in `T125`.

**Main objects.**
- `ArtinAllFields.SphereSpectrum.Cx` (`ArtinConjecture.AllFields.SphereSpectrum.StableLifts:4`): a functorial diagram $M : J \to \mathbf{Type}$ on a small category $J$ where each $M(j)$ is a differential graded $\mathbb{Z}/p\mathbb{Z}$-module (`IsDifferentialGraded (ZMod p) (M j)`) and morphisms in $J$ act by degree-$0$ chain maps; accompanied by `IsNat`, `IsMap` (degree-$e$ natural chain transformations), `Null` (chain-nullhomotopic natural maps), `Cx.Free` (representably generated free diagrams via `Cx.IsBasis`), and `Cx.Tens` (pointwise Leibniz tensor product). *Comparison:* concrete degree-indexed $\mathbb{F}_p$-chain-complex functor category on $J$, avoiding Mathlib's abstract monoidal model-category machinery while encoding shift degrees $e \in \mathbb{Z}$ explicitly.
- `ArtinAllFields.SphereSpectrum.HasTowers` (`ArtinConjecture.AllFields.SphereSpectrum.Join:14`): a `Prop` on a patched chain datum `Pa : CyclicPatchedModules.Patched E O` asserting that for every descending $p$-adic field tower $L_k \le L_0$ in `Fld E` ($0 \le k \le n$), level $S$, torus/letter data $(T, W)$, lattice map $\nu : \mathrm{Lat}(\mathrm{Fin}\,s, p^n) \to S_n.\mathrm{Tor}(N+1)$ intertwining cyclic rotation with $T.g$, adapted seed point $x : \mathrm{Pt}\,O\,(S.\mathrm{Tor}(N+1))\,R$ over a complete Noetherian local ring $R$, Teichmüller specialization $y : R \to W(\kappa)$ into Witt vectors of an algebraically closed $\mathbb{F}_p$-field $\kappa$ with interior reductions, and truncation level $j \neq 0$, there exist an algebraically closed extension $\kappa'/\kappa$, a $p^j$-truncation $\varphi : W(\kappa') \to R'$, and a trace tower $X : \mathrm{Tr.Tower}\,p\,\kappa'\,n\,(\mathrm{Lat.rot}(\mathrm{Fin}\,s, p^n, 1))$ modeling the flag-specialized patched complexes at every layer $k \le n$. *Comparison:* new library-specific bridge turning equivariant sphere-spectrum/Witt-vector fixed-point theory (in the spirit of Treumann–Venkatesh / Galatius–Venkatesh derived/Smith-theoretic patching) into Witt-truncated trace towers on patched Hecke complexes.

**Main theorems.**
- `ArtinAllFields.SphereSpectrum.Lim.layer` (`ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Main:18`): under `[Stable p]` and Riesz/summand hypotheses on an operator sequence $w_a = \prod Z(z_a)$ acting on an Iwasawa chain complex $Y$ at a moved Taylor–Wiles point $T$, models over truncated Witt group rings `MonoidAlgebra (TruncatedWittQuotient p j P) (Qt Γ i)` pass to the ultraproduct patched operator `Pat.patchedOperator₂` with controlled Fitting ideals.
- `ArtinAllFields.Pat.KroneckerClassFamily.Std.hasLadders` (`...SphereSpectrum.PatchedLimit.Main:54`): for every standard Kronecker class family $\kappa : \mathrm{KroneckerClassFamily}\,E\,W$ (`std : κ.Std`), the associated real patched complex `Pat.real κ` satisfies `GaloisLifts.HasLadders (Pat.real κ)`.
- `ArtinAllFields.GaloisLifts.HasLadders.hasTowers` (`...SphereSpectrum.Towers:21`): for any `Pa : CyclicPatchedModules.Patched E O`,
  $$\mathrm{GaloisLifts.HasLadders}(Pa) \;\wedge\; Pa.\mathrm{Imports} \;\Longrightarrow\; \mathrm{SphereSpectrum.HasTowers}(Pa).$$

**Links.**
- *Imports out (edges):* `T081 AllFields.Complexes` (74), `T227 AllFields.Chains` (55), `T123 AllFields.GammaSpaces` (22), `T125 AllFields.PatchedComplexes` (16), `T149 AllFields.BaseChange` (13), `Mathlib` (11), `T449 AllFields.Monodromy` (10), `T322 AllFields.RigidSpaces` (8).
- *Imported by (edges):* `T123 AllFields.GammaSpaces` (15), `T081 AllFields.Complexes` (2), `T335 AllFields.Assembly` (2), `T232 AllFields.Lifts` (2), `T125 AllFields.PatchedComplexes` (1).
- *Declaration reach:* 4,227 / 4,578 declarations reached from Exit EF (`303 / 309` modules).

**Results fed.** Feeds `T335` (`ArtinAllFields.Top.isReal` and `Top.partIII`) $\to$ `T011` (`EF.ordinary` $\to$ `EF.heads`), and through Exit EF the 23 `Results` theorems reached by upward declaration trace (18/26 by import closure).

#### T123 `ArtinConjecture.AllFields.GammaSpaces` (238 files, 31,996 lines, 4,398 declarations)

**What it builds.** Builds from scratch a self-contained model of Segal $\Gamma$-spaces, connective spectra, spherical Witt vectors, and cyclic $p^n$-equivariant fixed-point towers over a perfect characteristic-$p$ field $\kappa$ ($p \neq 2$). Its 30 subfolders construct pointed finite sets and simplicial $\Gamma$-sets (`Foundations` 533 lines, `Simplicial` 1,018 lines), smash/Day convolution and tensor products (`DayConvolution` 671 lines, `TensorProduct` 587 lines, `Products` 327 lines), delooping, fibrant replacement, straightening, and the stable homotopy category (`Delooping` 223 lines, `FibrantReplacement` 882 lines, `Straightening` 732 lines, `HomotopyCategory` 501 lines, `StableCategory` 1,079 lines, `StableRange` 1,606 lines, `StableHomology` 762 lines), Moore, Postnikov/Adams, Eilenberg–MacLane, and Picard objects (`MooreTheory` 1,536 lines, `AdamsTower` 1,323 lines, `EilenbergMacLane` 214 lines, `Picard` 1,122 lines, `Duality` 3,154 lines), spherical lifts and spherical Witt vectors (`SphericalLifts` 2,552 lines, `SphericalWittVectors` 2,027 lines, `IntegralLifts` 1,447 lines), and cyclic $p^n$-towers with Tate/Lefschetz trace (`TateEquivalence` 294 lines, `Equivariant` 287 lines, `CyclicTower` 566 lines). It outputs both `Tr.TraceOperator p κ` (`Equivariant.Trace`, consumed by `T149` and `T335`) and the cyclic fixed-locus tower construction `GammaSpaceModel.Ladder.towerOf` (consumed by `T108`).

**Main objects.**
- `ArtinAllFields.GammaSpaceModel.FinPt`, `Gam`, and `GSp` (`ArtinConjecture.AllFields.GammaSpaces.Foundations.Defs:4, 48, 55`): `FinPt` is the category of finite types with partial maps `K → Option L` (modeling pointed finite sets $K_+ \to L_+$ with basepoint `none`, wedge $K \oplus L$, and smash $K \times L$); `Gam` is its full subcategory on `Fin n` ($n \in \mathbb{N}$); `GSp := SimplicialObject GammaSet₂` is the category of simplicial $\Gamma$-sets. *Comparison:* same mathematical model of connective spectra as Segal (1974) and Bousfield–Friedlander $\Gamma$-spaces, formalized via partial functions `K → Option L` rather than pointed types.
- `ArtinAllFields.GammaSpaceModel.Lat` and `Lat.rot` (`...GammaSpaces.CyclicTower.Defs:10, 12`): for a finite index set $S$ and modulus $a \in \mathbb{N}$, $\mathrm{Lat}(S, a) := (\mathbb{Z}/a\mathbb{Z}) \to S \to \mathrm{Multiplicative}\,\mathbb{Z}$ with the cyclic coordinate-shift action $\mathrm{Lat.rot}(S,a) : \mathrm{Multiplicative}(\mathbb{Z}/a\mathbb{Z}) \to \mathrm{MulAut}(\mathrm{Lat}(S,a))$. *Comparison:* multiplicative permutation lattice for cyclic $p^k$-induction of tori.
- `ArtinAllFields.GammaSpaceModel.Ladder.Good` and `Ladder.Built` (`...GammaSpaces.CyclicTower.FixedLoci:9, 15`): for a $\Gamma$-space ladder $L : \mathrm{Ladder}\,S\,p\,\kappa\,n$ and level $k \le n$, `Built k` asserts the existence of a shift functor $\Phi$ on $\mathrm{GSp}$ of shift $N$ and a finite-dimensional $\kappa^\times$-equivariant simplicial-set diagram $B$ over `LayerGroup S (p^k)` modeling $(\mathrm{kap}_\kappa(\Phi))(L.X_k)$ such that for every $j \le k$ and Teichmüller character $\chi : \kappa^\times \to R$, the fixed-locus homology under $p^j \in \mathbb{Z}/p^k\mathbb{Z}$ agrees up to a uniform shift $M$ with the homology of the $j$-th stage diagram (`L.Good B j hj`). *Comparison:* new library-specific inductive invariant realizing geometric fixed-point/Tate collapse on $\Gamma$-space models of cyclic $p^n$-towers.

**Main theorems.**
- `ArtinAllFields.GammaSpaceModel.Ladder.built` and `Ladder.towerOf` (`ArtinConjecture.AllFields.GammaSpaces.CyclicTower.FixedLoci:82, 90`): for every odd prime $p \neq 2$, perfect field $\kappa$ of characteristic $p$, ladder $L : \mathrm{Ladder}\,S\,p\,\kappa\,n$, and $k \le n$, `L.Built k` holds (by induction from `built_zero` via `built_succ` and `built_of_approx`, using finite projective dimension of the cyclic whisker cone and iterated suspension); at $k = n$ this yields a trace tower `towerOf : Tr.Tower p κ n (Lat.rot S (p^n) (.ofAdd 1))`.
- `ArtinAllFields.Tr.Tower.exists_addEquiv_fixDiag` (`...GammaSpaces.CyclicTower.FixedLoci:108`): identifies the fixed-point diagram modules of a `Tr.Tower p κ n σ` after base change along $\varphi : W(\kappa) \to R$ with the corresponding `MonoidAlgebra R Λ` representation modules.

**Links.**
- *Imports out (edges):* `Mathlib` (19), `T149 AllFields.BaseChange` (15), `T108 AllFields.SphereSpectrum` (15), `T502 AllFieldsProofs.GammaSpaces` (7), `T048 ForMathlib` (5), `T227 AllFields.Chains` (5).
- *Imported by (edges):* `T108 AllFields.SphereSpectrum` (22), `T502 AllFieldsProofs.GammaSpaces` (7), `T232 AllFields.Lifts` (1), `T335 AllFields.Assembly` (1).
- *Declaration reach:* 3,875 / 4,398 declarations reached from Exit EF (`226 / 238` modules).

**Results fed.** Supplies `TraceOperator` and cyclic $\Gamma$-space fixed-locus towers to `T108`, `T149`, and `T335` $\to$ `T011` (`EF.ordinary` $\to$ `EF.heads`), feeding the 23 `Results` theorems on the Exit EF upward trace (18/26 by import closure).

#### T125 `ArtinConjecture.AllFields.PatchedComplexes` (246 files, 31,350 lines, 3,108 declarations)

**What it builds.** Constructs the ultraproduct-patched ordinary chain complexes over Iwasawa algebras attached to a Kronecker class family $\kappa$ over an imaginary quadratic setting $E$ at an odd prime $p$, and proves that when equipped with sphere-spectrum towers (`T108`) and Lefschetz trace congruence (`T149`), the resulting patched theory satisfies both `IsReal` and `EisensteinDivisorTheorem` (`T096`). Its 30 subfolders develop the graded matrix/chain calculus (`Frames` 690 lines, `OneModule` 951 lines, `BruhatCochains` 2,010 lines), two-index ultraproduct patching (`Stages` 937 lines, `Patching` 1,108 lines, `PatchedChains` 1,005 lines, `MeasureSequences` 1,447 lines), local geometry on character/deformation sheets (`Points` 1,312 lines, `InitialPoints` 2,208 lines, `MovedPoints` 1,764 lines, `SpecialPoints` 1,491 lines, `SmoothCrossing` 1,118 lines, `CurveWithParameters` 747 lines, `CommonCurve` 398 lines, `TangentVariation` 640 lines, `Thickenings` 504 lines, `SuccessiveStalks` 730 lines), and level raising, reflection, cyclicity, and continuation (`LevelRaising` 1,033 lines, `TameLevel` 1,458 lines, `Reflection` 1,316 lines, `Cyclicity` 1,040 lines, `Compression` 1,005 lines, `Continuation` 1,365 lines, `RankOne` 816 lines).

**Main objects.**
- `ArtinAllFields.Pat.StageIndex₂` and `Pat.StageUltrafilter₃` (`ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitDefs:35, 37`): `StageIndex₂ := ℕ × ℕ` and `StageUltrafilter₃ := NatHyperfilter.bind (fun j => NatHyperfilter.map (j, ·))`, a product of two non-principal ultrafilters on $\mathbb{N}$ used to pass simultaneously to the limit in Taylor–Wiles stage index and $p$-power coefficient/group-ring truncation. *Comparison:* Calegari–Geraghty chain-complex patching implemented via Scholze-style two-variable ultrafilters rather than sequential pigeonhole compactness.
- `ArtinAllFields.Pat.KroneckerClassFamily` (`...PatchedComplexes.PatchedChains.Defs:60`): for `E : ImagQuad p` and coefficient ring $W$, the dependent family $\forall (F : \mathrm{Fld}\,E)\,(m : \mathbb{N}),\; (F.\mathrm{side}\,m).\mathrm{KroneckerData}\,W$ supplying coherent Kronecker/Sczech data across all finite stages $m$. *Comparison:* new global-to-stage coherent packaging of Kronecker Eisenstein cocycle data for ultraproduct patching.
- `ArtinAllFields.CyclicPatchedModules.Chains` and `Patched` (`...PatchedComplexes.Patching.Hypotheses:12, 18`): `Chains S N Λ` bundles, for each family subset $\mathcal{S} \subseteq S.\mathrm{Fam}\,N$, a chain complex $Y(\mathcal{S}) : \mathrm{Cx}\,\Lambda$, a class-group measure operator $Z$, and Hecke endomorphisms $\mathrm{hecke}(\mathcal{S}, v, k)$; `Patched E O` bundles `ch` assigning `Chains S N (Iwasawa O Γ)` to every continuous torus map $S.\mathrm{Tor}\,N \to \Gamma$ into a finite $\mathbb{Z}_p$-module $\Gamma$, together with the rank-one Katz element `katz : Iwasawa O S.LevelClassGroup`. *Comparison:* chain-level Iwasawa-patched Hecke complex equipped with an intrinsic zeta/class-group operator $Z$ alongside Hecke operators.

**Main theorems.**
- `ArtinAllFields.Pat.real_imports` and `Pat.exists_imports` (`ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Main:17, 28`): for any $\kappa : \mathrm{KroneckerClassFamily}\,E\,W$, $\kappa.\mathrm{Std} \Rightarrow (\mathrm{real}\,\kappa).\mathrm{Imports}$ (verifying framing, Bruhat, parameter-swap, level-change, and Katz-zeta compatibility on the ultraproduct complex `real κ`); for $p \neq 2$, such $(W, \kappa, \mathrm{Std}, (\mathrm{real}\,\kappa).\mathrm{Imports})$ exists.
- `ArtinAllFields.CyclicPatchedModules.Patched.Imports.isReal`, `partIII`, and `exists_isXi` (`...PatchedComplexes.PatchedChains.Assembly:13, 17, 21`): given $H : Pa.\mathrm{Imports}$, `tow : SphereSpectrum.HasTowers Pa`, and `tr : p ≠ 2 → ∀ κ, Tr.TraceCongruence p κ`,
  $$\mathrm{IsReal}\bigl(Pa,\, Pa.\mathrm{toEnds.theory}\bigr) \;\wedge\; Pa.\mathrm{toEnds.theory.EisensteinDivisorTheorem}$$
  holds (`isReal` combines `Sd.partI H` from `T364` with `P.theory.partII` from `T149`; `partIII` invokes `Theory.partIII` from `T096`), and at every deep large level $S$ and seed point $\mathfrak{s} \triangleleft S.\mathbb{A}_O(n+1)$ there exists a Katz bounded measure $\theta$ generating the $\xi$-ideal at every $T$ with $S.\mathrm{DeepLE}\,T$.

**Links.**
- *Imports out (edges):* `T081 AllFields.Complexes` (48), `T322 AllFields.RigidSpaces` (43), `T096 AllFields.EisensteinDivisor` (33), `T364 AllFields.CharacterSpaces` (30), `T449 AllFields.Monodromy` (24), `T149 AllFields.BaseChange` (18), `T048 ForMathlib` (13), `T195 AllFieldsProofs.PatchedComplexes` (12).
- *Imported by (edges):* `T011 AllFields.EveryField` (62), `T120 AllFieldsProofs.BlockStep` (20), `T108 AllFields.SphereSpectrum` (16), `T195 AllFieldsProofs.PatchedComplexes` (14), `T232 AllFields.Lifts` (12), `T081 AllFields.Complexes` (9), `T335 AllFields.Assembly` (8).
- *Declaration reach:* 2,911 / 3,108 declarations reached from Exit EF (`239 / 246` modules).

**Results fed.** Directly feeds `T335` (`Assembly.PatchedChains`) and `T011` (`EF.ordinary` $\to$ `EF.heads`), and through Exit EF the 23 `Results` theorems on the upward trace (18/26 by import closure).

#### T335 `ArtinConjecture.AllFields.Assembly` (48 files, 6,137 lines, 612 declarations)

**What it builds.** Joins the $\Gamma$-space trace operator (`T123`), the Lefschetz trace congruence (`T149`), the sphere-spectrum tower property (`T108`), the Kronecker ultraproduct patched complex (`T125`), and the Eisenstein divisor theorem (`T096`) into the unconditional ordinary theorems `Top.isReal`, `Top.partIII`, and `Top.supported`, and provides Koszul/Cayley–Hamilton nullhomotopy and stage-annihilator lemmas on flag/lattice Hecke representations (`StageAnnihilator` 1,629 lines, `Induction` 835 lines, `NullHomotopy` 644 lines, `PrincipalSeries` 491 lines, `Support` 398 lines, top-level files 2,140 lines).

**Main objects.**
- `ArtinAllFields.Top.hecke` and `Top.Chr.rep` (`ArtinConjecture.AllFields.Assembly.Induction.FlagsLatticesDefs:19, 57`): adelic lattice Hecke operators at finite places $v$ and indices $i \in \mathrm{Fin}\,N$ on functions on $\mathrm{GL}_N(\mathbb{A}_K)$, and the associated $\mathrm{GL}_N(K)$-representation over $\Lambda$. *Comparison:* standard double-coset Hecke operators on adelic lattice functions.

**Main theorems.**
- `ArtinAllFields.Top.traceCongruence` (`ArtinConjecture.AllFields.Assembly.PatchedChains:15`): for every odd prime $p \neq 2$ and algebraically closed field $k$ of characteristic $p$, `Tr.TraceCongruence p k` holds unconditionally by applying `Tr.TraceOperator.congruence` (`T149`) to `GammaSpaceModel.traceOperator p k odd` (`T123`).
- `ArtinAllFields.Top.isReal`, `Top.partIII`, and `Top.supported` (`...Assembly.PatchedChains:18, 21, 24`): for any standard Kronecker class family $\kappa : \mathrm{Pat.KroneckerClassFamily}\,E\,W$ (`s : κ.Std`),
  $$\mathrm{CyclicPatchedModules.IsReal}\bigl(\mathrm{Pat.real}\,\kappa,\, (\mathrm{Pat.real}\,\kappa).\mathrm{toEnds.theory}\bigr) \;\wedge\; (\mathrm{Pat.real}\,\kappa).\mathrm{toEnds.theory.EisensteinDivisorTheorem}$$
  holds, and `Supported` holds unconditionally for all odd primes $p$ and `E : ImagQuad p`.

**Links.**
- *Imports out (edges):* `T453 AllFields.IwahoriLevel` (9), `T081 AllFields.Complexes` (8), `T125 AllFields.PatchedComplexes` (8), `T048 ForMathlib` (7), `T193 AllFields.GaloisPoints` (6), `T322 AllFields.RigidSpaces` (5), `T439 AllFieldsProofs.ClassFieldTheory` (4), `Mathlib` (4).
- *Imported by (edges):* `T011 AllFields.EveryField` (11), `T232 AllFields.Lifts` (10), `T195 AllFieldsProofs.PatchedComplexes` (5), `T052 AllFieldsProofs.EveryField` (5), `T193 AllFields.GaloisPoints` (1), `T108 AllFields.SphereSpectrum` (1).
- *Declaration reach:* 401 / 612 declarations reached from Exit EF (`38 / 48` modules).

**Results fed.** Directly imported by `ArtinConjecture.AllFields.EveryField.ParallelLoci.Ordinary` to discharge `EF.ordinary` in `T011`, feeding all 23 `Results` theorems on the Exit EF upward trace (18/26 by import closure).

#### T453 `ArtinConjecture.AllFields.IwahoriLevel` (13 files, 1,926 lines, 257 declarations)

**What it builds.** Develops the local Iwahori–Hecke and framed-flag Schwartz algebra for $\mathrm{GL}_\iota(F)$ over a non-archimedean local field $F$ with coefficients in a commutative ring $\Lambda$ where a tame root-of-unity order vanishes (`IsDeep Λ U`). It identifies finitely supported functions on cosets of an Iwahori subgroup with diagonal subgroup $U \le F^\times$ with framed-flag locally constant compactly supported functions on $\mathrm{GL}_\iota(F)$, proves compatibility with diagonal torus action, level change, and Weyl-group operators, and gives a polynomial Vandermonde discriminant expansion separating the trivial Weyl permutation.

**Main objects.**
- `ArtinAllFields.Loc.IsDeep` (`ArtinConjecture.AllFields.IwahoriLevel.Defs:12`): a `Prop` on a subgroup $U \le F^\times$ extending `IsTame U` by requiring an integer $n \in \mathbb{N}$ with $|n|_F = 1$, $n = 0$ in $\Lambda$, and a primitive $n$-th root of unity $\zeta \in U$. *Comparison:* deep tame pro-$p$/congruence condition on the diagonal torus of an Iwahori subgroup modulo $n$ (analogous to Diamond/Taylor–Wiles auxiliary congruence subgroups where $U$ contains an auxiliary root of unity trivial mod $p^k$).
- `ArtinAllFields.Loc.integ` (`...IwahoriLevel.Defs:51`): the $\Lambda$-linear intertwining map $\Lambda[\mathrm{GL}_\iota(F)/\mathrm{Iw}_\iota(U)] \to (\mathrm{GL}_\iota(F) \to \Lambda)$ embedding finitely supported Iwahori-with-$U$ coset functions into framed-flag Schwartz functions on $\mathrm{GL}_\iota(F)$. *Comparison:* standard realization of Iwahori-fixed/pro-$p$-Iwahori-fixed vectors inside $\mathcal{C}_c^\infty(\mathrm{GL}_\iota(F), \Lambda)$.

**Main theorems.**
- `ArtinAllFields.Loc.integ_injective` and `Loc.range_integ` (`ArtinConjecture.AllFields.IwahoriLevel.SchwartzFramedFlags:14, 16`): under `IsDeep Λ U`, `integ Λ U` is injective with image `framedFlagSchwartzFunctions ι Λ U`, and intertwines left $\mathrm{GL}_\iota(F)$-translation (`integ_smul`), diagonal torus action (`integ_tor`), tame level-change Hecke operators (`integral_comp_hecke_one`), and Weyl permutations (`weyl_comp_hecke_one`).
- `ArtinAllFields.Loc.exists_disc_expansion` (`...SchwartzFramedFlags:33`): for any finite decidable index type $\iota$, there exist $a_k, b_k \in \mathbb{Z}[X_i : i \in \iota]$ such that for every permutation $w \in \mathrm{Perm}(\iota)$,
  $$\sum_{k=0}^{n-1} a_k \cdot (w \cdot b_k) = \begin{cases} \prod_{i \neq j} (X_i - X_j) & \text{if } w = 1, \\ 0 & \text{if } w \neq 1. \end{cases}$$

**Links.**
- *Imports out (edges):* `T048 ForMathlib` (3), `Mathlib` (1).
- *Imported by (edges):* `T011 AllFields.EveryField` (13), `T195 AllFieldsProofs.PatchedComplexes` (12), `T335 AllFields.Assembly` (9), `T052 AllFieldsProofs.EveryField` (9), `T081 AllFields.Complexes` (4), `T125 AllFields.PatchedComplexes` (4).
- *Declaration reach:* 248 / 257 declarations reached from Exit EF (`13 / 13` modules).

**Results fed.** Local Iwahori–Schwartz input to `T081`, `T125`, `T335`, and `T011`, feeding the 23 `Results` theorems on the Exit EF upward trace (18/26 by import closure).

#### T491 `ArtinConjecture.AllFields.RankOne` (9 files, 1,043 lines, 84 declarations)

**What it builds.** Connects adelic class field theory, Tate local $\gamma$-factor inductivity, Artin $L$-function formalism, and $p$-adic avatars of algebraic Hecke characters to produce the rank-one Katz $p$-adic measure theorem (`ArtinAllFieldsProofs.C.Main`) over standard CM base settings `ArtinSoluble.Z.Base p`.

**Main objects.**
- `ArtinAllFields.RankOneForms.ClassFieldTheory₄.exists_hom` (`ArtinConjecture.AllFields.RankOne.ClassFieldTheory:113`): constructs the continuous global reciprocity quotient homomorphism $r : \mathrm{Gal}(k, S) \to G_k / \mathrm{galKer}(k,S)$ matching `WeilDeligneTheory.globalArtinMap₂` globally and sending local ideles of valuation $b$ at finite places $u$ to Frobenius elements of degree $-b$. *Comparison:* inverse-Frobenius normalized ray-class Artin reciprocity map tailored to the `ArtinAllFieldsProofs.Z` quotient groups.

**Main theorems.**
- `ArtinAllFields.RankOneForms.target`, `rankOneKatzMeasure_of_isStd₂`, and `c01` (`ArtinConjecture.AllFields.RankOne.Main:10, 12, 15`): establishes `ArtinAllFieldsProofs.Z.Target` from reciprocity, Tate local constants, and local index inputs; deduces `ArtinAllFieldsProofs.C.RankOneKatzMeasure B` for every standard base $B : \mathrm{ArtinSoluble.Z.Base}\,p$ via `RegularReciprocity.LocalGlobal₂.locSan.1`, `classFieldTheory_holds₃`, `padicAvatarExists_holds`, and `bridge`; and concludes `ArtinAllFieldsProofs.C.Main`.

**Links.**
- *Imports out (edges):* `T130 AllFieldsProofs.LFunctions` (60), `T439 AllFieldsProofs.ClassFieldTheory` (17), `T103 SolubleLayers.ZetaCocycles` (4), `T132 Functoriality.SmallRank.ClassFieldTheory` (3), `T070 SolubleLayers.CharacterMainConjecture` (2), `T434 AllFieldsProofs.Adeles` (1), `T081 AllFields.Complexes` (1), `T465 AllFieldsProofs.Statements` (1).
- *Imported by (edges):* `T081 AllFields.Complexes` (1, supplying Katz's $p$-adic measure to `ZetaKatzMeasure`).
- *Declaration reach:* 69 / 84 declarations reached from Exit EF (`9 / 9` modules).

**Results fed.** Supplies the rank-one CM Katz $p$-adic $L$-measure `c01` to `T081` (`exists_kroneckerClassFamily`) $\to$ `T011` (`EF.ordinary` $\to$ `EF.heads`), feeding the 23 `Results` theorems on the Exit EF upward trace (18/26 by import closure).

#### T520 `ArtinConjecture.AllFields.Selmer` (6 files, 670 lines, 43 declarations)

**What it builds.** Proves local-global Poitou–Tate duality and auxiliary-prime Selmer cocycle comparison lemmas for totally complex limit number fields $K \le \mathbb{G}_p$ at "marked deep" primes $\langle w, \tau, \varphi \rangle$ outside the ramification set $S$, showing both how a global 2-cocycle obstruction is killed by a scalar multiple when orthogonal to dual Selmer 1-cocycles (`smul_obstruction`) and when adding an auxiliary prime $w \notin S$ leaves Selmer cocycle spaces unchanged (`selmerCocyclesTrivialOn_add`, `unram_of_orth`).

**Main objects.**
- `ArtinAllFields.AppS.SelmerObstruction.Good` (`ArtinConjecture.AllFields.Selmer.Obstruction.FiniteModules:9`): predicate on a smooth $K$-representation $\rho$ on a finite $p^n$-torsion module $M$ unramified outside $S$ (`TrivialOn ρ w.I` for $w \notin S$). *Comparison:* standard finite $p$-primary Galois module with restricted ramification in Greenberg/Wiles Selmer theory.

**Main theorems.**
- `ArtinAllFields.AppS.inv_deep` (`ArtinConjecture.AllFields.Selmer.Statements:16`): at a marked deep prime $\langle w, \tau, \varphi \rangle$ of $K$ (with tame inertia generator $\tau$ and Frobenius lift $\varphi$), there exists a unit $u \in \mathbb{Z}_p^\times$ such that for every twist representation $\alpha$ and local 2-cocycle $c \in Z^2(D_w, \alpha)$, the local Tate invariant $\mathrm{Dual.inv}_w(c)$ equals $u \cdot (c(\tau,\varphi) - c(\varphi,\tau))$.
- `ArtinAllFields.AppS.smul_obstruction`, `selmerCocyclesTrivialOn_add`, and `unram_of_orth` (`...Selmer.Statements:20, 36, 41`): for totally complex $K$ and dual representations $(\rho, \rho')$ unramified outside $S$ with local Selmer subspaces $B^1(D_{v_i}, \rho) \le L_i \le Z^1(D_{v_i}, \rho)$, if $k$ annihilates the dual Selmer group $H^1_{\mathcal{L}^\perp}(K_S/K, \rho')$ then any global 2-cocycle $c \in Z^2(K, \rho)$ unramified outside $S$ and locally trivialized by $t_i$ on $D_{v_i}$ has $k \cdot c$ globally trivialized by a smooth cochain $u$ unramified outside $S$ with $k t_i - u \in L_i$; moreover, for a matrix representation $\rho$ over a complete Noetherian local ring $A$ and $w \notin S$ marked deep with $\det(1 - \rho(\varphi)) \neq 0$, enlarging $S$ by $w$ does not change `selmerCocyclesTrivialOn`, and Tate-pairing orthogonality against a cocycle $h$ with $\ell \cdot h(\varphi) \neq 0$ forces unramifiedness at $w$.

**Links.**
- *Imports out (edges):* `T146 SolubleLayers.SelmerGroups` (11).
- *Imported by (edges):* `T076 AllFieldsProofs.RankInduction` (5), `T052 AllFieldsProofs.EveryField` (5), `T011 AllFields.EveryField` (2), `T149 AllFields.BaseChange` (1), `T295 AllFieldsProofs.Selmer` (1), `T232 AllFields.Lifts` (1).
- *Declaration reach:* 27 / 43 declarations reached from Exit EF (`6 / 6` modules).

**Results fed.** Supplies Taylor–Wiles auxiliary-prime Selmer annihilation and obstruction killing to `T076`, `T052`, `T149`, and `T011`, feeding the 23 `Results` theorems on the Exit EF upward trace (18/26 by import closure).

#### T081 `ArtinConjecture.AllFields.Complexes` (408 files, 61,766 lines, 7,592 declarations)

**What it builds.** Defines the axiomatic patched-sheet `Theory E O` over an imaginary quadratic setting $E$ at an odd prime $p$ (`Statement.lean`), constructs ordinary adelic chain complexes on $\mathrm{GL}_n(\mathbb{A}_K)$ (`OrdinaryChains` 18,932 lines, `Boundary` 6,856 lines), builds Sczech–Kronecker distributions and Eisenstein cocycle data (`KroneckerClass` 8,356 lines), and constructs the zeta operator and Katz $p$-adic measure (`ZetaOperator` 27,215 lines). It proves both uniform framing bounds between rank-$n$ and rank-$(n+1)$ ordinary complexes (`Zeta.framed`) and the existence of a standard Kronecker class family over $W(\overline{\mathbb{F}}_p)$ (`ZetaKatzMeasure.exists_kroneckerClassFamily`) whose Selmer determinant matches the Iwasawa $\xi$-element (`xi_map`).

**Main objects.**
- `ArtinAllFields.Theory`, `Theory.IsPointOfSheet`, `Theory.IsKatz`, and `Theory.ComplexesTheorems` (`ArtinConjecture.AllFields.Complexes.Statement:7, 25, 28, 100`): for `E : ImagQuad p` and coefficient ring $O$, `Theory E O` assigns to every local-ring character-torus point $x : \mathrm{Pt}\,O\,(S.\mathrm{Tor}\,N)\,R$ two ideals `T x`, `sheet x` $\triangleleft R$ and unramified Hecke polynomials `hecke x v` $\in R[X]$; `IsPointOfSheet x` requires `S.Near x ∧ Th.sheet x = ⊥`; `IsKatz θ` axiomatizes a bounded measure family $\theta : S.\mathrm{BoundedMeasures}\,\mathfrak{s}$ at a seed ideal $\mathfrak{s} \triangleleft S.\mathbb{A}_O(N)$ by reduction to products of rank-one zeta twists modulo global character ideals (`reduce`), Euler-factor removal $\theta(T \cup \{w\}) = P_w(\chi(\mathrm{Frob}_w))\theta(T)$ (`euler`), Eisenstein sheet cutting $\mathrm{sheet}(x) = (\mathrm{aug}(\theta.L(x)), \int \theta.L(x)\,d\varepsilon_F)$ when the $(N+1)$-st character is trivial (`cut`), and a Kummer-derivative reciprocity law (`law`); `ComplexesTheorems` bundles unit splitting `hypU`, levelwise axioms `AtLevel S (n+1)`, the rank-one base case `one`, and tame level-lowering `Lowers x x₀`. *Comparison:* new axiomatic formulation of a Hida/ordinary Hecke eigenvariety sheet paired with a $p$-adic Eisenstein–Katz measure cutting out reducible walls.
- `ArtinAllFields.Cx.wild` and `Cx.Lc.IsSch` (`...Complexes.OrdinaryChains.AdelicCoordinates:12`, `...Local.Integration:62`): `wild` is the set of places $v$ of $K$ dividing $p$; `IsSch O f` is the inductive class of locally constant test indicator sums on local adelic spaces generated by compact-open test sets `Kron.IsTest O U`. *Comparison:* algebraic Bruhat–Schwartz functions over general coefficient rings $W$.

**Main theorems.**
- `ArtinAllFields.Zeta.framed` (`ArtinConjecture.AllFields.Complexes.ZetaOperator.Frame:7`): for every rank $n \neq 0$, ramified-place count bound $s$, and field-degree bound $D$, there exists an explicit degree bound $i \mapsto |i| + B(n,s,D) + Dn + 2(D+s) + 1$ such that for every prime $p$, number field $K$ with $[K:\mathbb{Q}] \le D$, set of places $S$ with $|S| \le s$, nilpotent-$p$ ring map $f : A_0 \to A$, compatible Kronecker data $(\kappa_0, \kappa)$, and stage ordinary DG complexes $\Psi_E$ (rank $n$) and $\Psi_Y$ (rank $n+1$), there exists $c \in A_0^\times$ giving a framed boundary comparison `Framed κ S n χ ... (f c) bound (.ofSys κ hE) (.ofSys κ hY)`.
- `ArtinAllFields.Zeta.ZetaKatzMeasure.exists_kroneckerClassFamily` and `xi_map` (`...ZetaOperator.KatzMeasure.SelmerDeterminant:22, 116`): for every odd prime $p \neq 2$ and `E : ImagQuad p`, using `ℂ ≃+* PadicAlgCl p`, CM Katz measures (`q.exists_katz` from `T491`), and Sczech–Kronecker residues (`exists_kron`), there exists $\kappa : \mathrm{KroneckerClassFamily}\,E\,(\mathrm{Witt}\,p)$ with $\mathrm{Nonempty}\,\kappa.\mathrm{Std}$, and in every $p$-coefficient ring $W$ the Selmer determinant element `C.xi W E F.K S.set` is associated to the image of `S.zeta` in the level class-group ring.
- `ArtinAllFields.Theory.ComplexesTheorems.cut` (`...Complexes.Statement:108`): under `Th.ComplexesTheorems`, any Katz measure $\theta$ at a large level $S$ cuts out the $(n+2)$-variable sheet ideal at every deep large level $T \ge S$ along the Eisenstein wall by the augmentation and cyclotomic-derivative ideal $\bigl(\mathrm{aug}(\theta.L(x)),\, T.\mathrm{int}(\theta.L(x), F.d\varepsilon)\bigr)$.

**Links.**
- *Imports out (edges):* `T227 AllFields.Chains` (113), `T103 SolubleLayers.ZetaCocycles` (28), `T070 SolubleLayers.CharacterMainConjecture` (15), `T125 AllFields.PatchedComplexes` (9), `Mathlib` (6), `T449 AllFields.Monodromy` (6), `T048 ForMathlib` (4), `T453 AllFields.IwahoriLevel` (4), `T491 AllFields.RankOne` (1).
- *Imported by (edges):* `T011 AllFields.EveryField` (192), `T108 AllFields.SphereSpectrum` (74), `T125 AllFields.PatchedComplexes` (48), `T052 AllFieldsProofs.EveryField` (46), `T313 AllFieldsProofs.Finiteness` (13), `T195 AllFieldsProofs.PatchedComplexes` (12), `T335 AllFields.Assembly` (8).
- *Declaration reach:* 7,162 / 7,592 declarations reached from Exit EF (`404 / 408` modules).

**Results fed.** Directly imported by `ArtinConjecture.AllFields.EveryField.ParallelLoci.Ordinary` (supplying `exists_kroneckerClassFamily`, `wittAlg`, `witt_coef`) and throughout `T011`, `T108`, `T125`, `T335` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T096 `ArtinConjecture.AllFields.EisensteinDivisor` (331 files, 46,206 lines, 4,102 declarations)

**What it builds.** Proves Part III of a patched sheet theory (`Theory.partIII : Th.EisensteinDivisorTheorem`) together with twist extension (`EisensteinDivisorTheorem.isXi`), showing that Katz Eisenstein measures constructed near an initial reducible seed point extend analytically along chains of Galois/torus points (`Ladder` 19,451 lines; `Continuation` 26,080 lines, including Schur-complement cone reductions and regularity propagation; `AllTwists` 514 lines) and generate the $\xi$-divisor ideal at all deep levels.

**Main objects.**
- `ArtinAllFields.EisensteinContinuation₃.RegAt` and `ConeAux.Carry` (`ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity:58`, `...Cone.SchurReduction:116`): local regularity predicate `RegAt φ 𝔪 𝔤 x` for ring elements modulo a prime ideal $\mathfrak{z}$ and Schur-complement matrix equivalence `Carry 𝔶 B B₁ C C₁` used to propagate divisor divisibility across singular crossings of sheet components. *Comparison:* commutative-algebraic Weierstrass/Schur divisor-continuation machinery over complete local Iwasawa rings.
- `ArtinAllFields.Pt.fin` (`...EisensteinDivisor.Ladder.HeckeFunctions:40`): lifts a character-torus point $x : \mathrm{Pt}\,O\,\Gamma\,R$ and an open subgroup $U \le \Delta$ of a finite $\mathbb{Z}_p$-module $\Delta$ to a group-algebra point in $\mathrm{Pt}\,O\,(\Gamma \times \Delta)\,(R[\Delta/U])$. *Comparison:* finite-layer character-twist deformation point.

**Main theorems.**
- `ArtinAllFields.EisensteinLadder.Hyp.all`, `Hyp.katzAt`, and `ArtinAllFields.Theory.partIII` (`ArtinConjecture.AllFields.EisensteinDivisor.Main:19, 48, 57`): any spreading property $Q$ holding at generic site centers of an inductive ladder hypothesis `Hyp Th n` holds at every chain point $\mathfrak{s} \triangleleft S.\mathbb{A}_O(n+2)$; inductively across cyclic steps `Hyp.cyc` and `Hyp.partA_succ`, this proves `KatzAt Th 𝔰` at all chain points and yields
  $$\mathrm{Th.ComplexesTheorems} \;\wedge\; \mathrm{Th.BaseChangeTheorems} \;\wedge\; \mathrm{Th.Moves} \;\Longrightarrow\; \mathrm{Th.EisensteinDivisorTheorem}.$$
- `ArtinAllFields.Theory.EisensteinDivisorTheorem.isXi` (`...EisensteinDivisor.AllTwists:6`): under `EisensteinDivisorTheorem`, `ComplexesTheorems`, `BaseChangeTheorems`, witness condition `F.F1`, and a deep large level $S$, any extendable Katz bounded measure $\theta : S.\mathrm{BoundedMeasures}\,\mathfrak{s}$ satisfies `Th.GeneratesXiIdeal θ T` at every $T$ with $S.\mathrm{DeepLE}\,T$.

**Links.**
- *Imports out (edges):* `T193 AllFields.GaloisPoints` (111), `T149 AllFields.BaseChange` (81), `T364 AllFields.CharacterSpaces` (39), `T124 AllFieldsProofs.BaseChange` (37), `T449 AllFields.Monodromy` (32), `T048 ForMathlib` (24), `T221 SolubleLayers.Algebra` (21), `T146 SolubleLayers.SelmerGroups` (19).
- *Imported by (edges):* `T124 AllFieldsProofs.BaseChange` (51), `T125 AllFields.PatchedComplexes` (33), `T011 AllFields.EveryField` (24), `T076 AllFieldsProofs.RankInduction` (9), `T081 AllFields.Complexes` (2), `T193 AllFields.GaloisPoints` (2).
- *Declaration reach:* 3,785 / 4,102 declarations reached from Exit EF (`320 / 331` modules).

**Results fed.** Supplies `Theory.partIII` and `EisensteinDivisorTheorem.isXi` to `T125`, `T335`, and `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T149 `ArtinConjecture.AllFields.BaseChange` (170 files, 23,214 lines, 2,781 declarations)

**What it builds.** Proves Part II of a patched sheet theory (`Theory.ComplexesTheorems.partII : Th.BaseChangeTheorems`) from a Witt-vector Lefschetz fixed-point congruence (`Tr.TraceOperator.congruence : TraceCongruence p κ` for $p \neq 2$). Its subfolders cover the abstract Lefschetz trace congruence (`LefschetzCongruence` 10,086 lines), vanishing orders, conic counts, and intersection lengths on Iwasawa character sheets (`VanishingOrder` 1,889 lines, `ConicCount` 1,572 lines, `FormalExpansion` 1,186 lines, `IntersectionLength` 1,138 lines), local reciprocity for units and Selmer classes (`Units` 1,401 lines, `SelmerClasses` 1,828 lines), cyclic field towers and Artin formalism (`Towers` 1,292 lines, `Artin` 1,212 lines), and the sheet base-change map (`Main` 859 lines, `GenericPoints` 751 lines).

**Main objects.**
- `ArtinAllFields.Tr.TraceOperator` and `Tr.TraceCongruence` (`ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.TraceTheorem.Statements:8, 13`): for a prime $p$ and field $\kappa$, `TraceOperator p κ` asserts that for every $p$-adic homology theory $h$, additive functional $\ell : W(\kappa) \to \mathbb{Z}_p$, finite-dimensional $\kappa^\times$-space $X$ with finite Teichmüller chain cohomology, group action $\rho : \Gamma \to \mathrm{Aut}(X)$, and commuting endomorphism $F$, there is a class $\Xi$ marking $\ell(\mathrm{Lef}_{\mathrm{Teich}}(\rho(s(1)), F))$ across all cyclic subgroups $s : \mathbb{Z}/p^n\mathbb{Z} \to \Gamma$; `TraceCongruence p κ` asserts that whenever $g, t \in \mathrm{Aut}(X)$ satisfy $g^{p^{n+1}} = 1$ and $t$ commutes with all conjugates $g^i t g^{-i}$,
  $$p^{\lfloor n/2 \rfloor} \;\Big|\; \mathrm{Lef}_{\mathrm{Teich}}\bigl(g,\, (tg)^{p^{n+1}}\bigr) - \mathrm{Frob}_{W(\kappa)}\!\Bigl(\mathrm{Lef}_{\mathrm{Teich}}\bigl(g^p,\, g(tg^p)^{p^n}\bigr)\Bigr) \quad \text{in } W(\kappa).$$
  *Comparison:* Dwork–Zakharevich–Illusie Witt-vector Lefschetz congruence for commuting cyclic $p$-power iterates, proved here from $\Gamma$-space homology classes evaluated against complex characters $\chi : \mathbb{Z}/p^{n+1}\mathbb{Z} \to \mathbb{C}^\times$ of order $p$.

**Main theorems.**
- `ArtinAllFields.Tr.TraceOperator.congruence` (`ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Main:10`): for $p \neq 2$ and perfect $\kappa$ of characteristic $p$, $\mathrm{TraceOperator}\,p\,\kappa \Longrightarrow \mathrm{TraceCongruence}\,p\,\kappa$.
- `ArtinAllFields.Theory.ComplexesTheorems.partII` (`...BaseChange.Main.Assembly:8`) and `on_baseChange_of_isTowerSeed` (`...BaseChange.Main.Map:134`): `Th.ComplexesTheorems` and `Th.Congruence` imply `Th.BaseChangeTheorems` (bundling `levels`, `baseChange`, `artin`, and `katzUnique`), and in particular preserve sheet membership $x \mapsto \mathrm{bc}(x, l.\mathrm{le})$ along cyclic layer seeds (`sheet_bc_le_sheet`).

**Links.**
- *Imports out (edges):* `T124 AllFieldsProofs.BaseChange` (43), `T449 AllFields.Monodromy` (17), `Mathlib` (14), `T221 SolubleLayers.Algebra` (11), `T364 AllFields.CharacterSpaces` (9), `T322 AllFields.RigidSpaces` (9), `T146 SolubleLayers.SelmerGroups` (7), `T048 ForMathlib` (4).
- *Imported by (edges):* `T124 AllFieldsProofs.BaseChange` (122), `T096 AllFields.EisensteinDivisor` (81), `T125 AllFields.PatchedComplexes` (18), `T011 AllFields.EveryField` (15), `T123 AllFields.GammaSpaces` (15), `T108 AllFields.SphereSpectrum` (13).
- *Declaration reach:* 2,648 / 2,781 declarations reached from Exit EF (`168 / 169` modules).

**Results fed.** Supplies `TraceOperator.congruence` and `partII` to `T125`, `T096`, `T335` $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T193 `ArtinConjecture.AllFields.GaloisPoints` (123 files, 16,267 lines, 1,863 declarations)

**What it builds.** Studies the Zariski geometry, Borel-filtration tangent dimensions, Selmer matrices, dual cocycles, Jordan-block collisions, and generic openness of $(n+1)$-dimensional triangular/framed Galois representation points over $F \in \mathrm{Fld}\,E$. Its 13 subfolders (`GeneratorsRelations`, `SelmerMatrices`, `DualCocycles`, `NonSpanningLocus`, `TangentDimension`, `Coincidences`, `FramedLifting`, `Derivations`, `InitialPointMinimality`, `TripleProducts`, `Representability`, `SingleCollision`, `FlagPaths`, plus 6,361 lines of top-level files) prove that seeded Galois loci are Zariski-open away from explicit ideals (`Seeded.seeds_open`) and can be moved by auxiliary deep primes to turn off mild local collisions (`Point.Mild.play_turns`).

**Main objects.**
- `ArtinAllFields.Gal.Mat`, `Gal.Dec`, and `Gal.Point` (`ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra:7`, `...LocalGenerators:13`, `...ZariskiTangent:18`): `Mat n R := Matrix (Fin (n+1)) (Fin (n+1)) R`, `Dec v` is the local decomposition subgroup $D_v \cap F.G$, and `Point R` represents a ring homomorphism out of a universal framed/triangular Galois deformation algebra into $R$. *Comparison:* Mazur/Kisin framed Galois representation points specialized to $(n+1) \times (n+1)$ reducible/Borel-filtered families.

**Main theorems.**
- `ArtinAllFields.Gal.GenericPointOpenness.eventually_link` and `Seeded.seeds_open` (`ArtinConjecture.AllFields.GaloisPoints.Openness:38, 58`): link conditions on prime ideals survive along ultrafilters avoiding prime collisions at $w \in S$, and under `Seeded n b S` there exists $s \notin I_0(n,b,S)$ such that every point $z$ of $Y(n,b,S)$ containing $I_0(n,b,S)$ in its kernel with $s \notin \ker z$ satisfies `z.IsSeed`.
- `ArtinAllFields.Gal.Point.Mild.play_turns` (`...GaloisPoints.Turn:9`): at a deep prime $v$ where a point $z$ of corank $n$ has a Jordan block (`z.pt.Jordan v i`) and a mild collision `z.Mild {v} i k`, for eventually all auxiliary levels $T$ in `z.play` apart at new deep primes, the moved point `z.at l` turns the flag direction (`Turns v i k`).

**Links.**
- *Imports out (edges):* `T157 AllFieldsProofs.GaloisPoints` (60), `T146 SolubleLayers.SelmerGroups` (31), `T449 AllFields.Monodromy` (16), `T149 AllFields.BaseChange` (13), `Mathlib` (4), `T048 ForMathlib` (3), `T221 SolubleLayers.Algebra` (2), `T096 AllFields.EisensteinDivisor` (2).
- *Imported by (edges):* `T096 AllFields.EisensteinDivisor` (111), `T157 AllFieldsProofs.GaloisPoints` (105), `T011 AllFields.EveryField` (103), `T076 AllFieldsProofs.RankInduction` (53), `T052 AllFieldsProofs.EveryField` (30), `T232 AllFields.Lifts` (22).
- *Declaration reach:* 1,748 / 1,863 declarations reached from Exit EF (`120 / 123` modules).

**Results fed.** Core Galois deformation-locus geometry for `T096`, `T076`, and `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T227 `ArtinConjecture.AllFields.Chains` (75 files, 13,300 lines, 1,789 declarations)

**What it builds.** Builds differential graded $R$-modules with homotopy calculus, Borel–Serre / Tits building fundamental chain families for $\mathrm{GL}_N(K)$ with coordinate-subspace parabolic cuts, locally finite function duality, and correspondence cross-products (`PoincareDuality` 2,797 lines, `Cuts` 1,953 lines, `LocallyFiniteFunctions` 1,076 lines, top-level files 7,474 lines).

**Main objects.**
- `ArtinAllFields.Ch.IsDifferentialGraded` and `Ch.Htpy` (`ArtinConjecture.AllFields.Chains.Homotopy:10, 140`): $\mathbb{Z}$-graded $R$-modules equipped with a square-zero differential (with degree projections `part n`) and degree-$e$ chain homotopies `Htpy R e f g`. *Comparison:* direct single-module differential graded $R$-module formalism (all degrees summed inside one module $M$ with projection endomorphisms) used throughout `AllFields`.

**Main theorems.**
- `ArtinAllFields.Ch.exists_fund`, `Fib.IsFund.cut`, `Fib.IsFund.face`, and `exists_fund_tits` (`ArtinConjecture.AllFields.Chains.Duality:10, 13, 17, 21`): constructs $\mathrm{GL}_N(K)$-equivariant fundamental chain classes in top dimension $\dim X(K,N)$ on neat arithmetic stabilizers (`fib K N m`), restricts them to parabolic coordinate-subspace cuts (`par F`) in the interior and to dimension $\dim X(K,N)-1$ on boundary faces, and induces the Solomon–Tits fundamental class on `tits K N` in degree $\dim X(K,N)-1$.

**Links.**
- *Imports out (edges):* `T016 SolubleLayers.LinearMethod` (3), `Mathlib` (2), `T335`, `T103`, `T281`, `T048`, `T125` (1 each).
- *Imported by (edges):* `T081 AllFields.Complexes` (113), `T108 AllFields.SphereSpectrum` (55), `T011 AllFields.EveryField` (31), `T052 AllFieldsProofs.EveryField` (9), `T125 AllFields.PatchedComplexes` (8), `T195 AllFieldsProofs.PatchedComplexes` (5), `T123 AllFields.GammaSpaces` (5).
- *Declaration reach:* 1,730 / 1,789 declarations reached from Exit EF (`74 / 74` modules).

**Results fed.** Supplies the Borel–Serre / Solomon–Tits fundamental chain and DG homotopy infrastructure to `T081`, `T108`, `T125`, and `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T232 `ArtinConjecture.AllFields.Lifts` (98 files, 12,882 lines, 1,507 declarations)

**What it builds.** Constructs universal Galois lifting rings, tame-level and congruence-subgroup homology finiteness/classicality control, principal-series filtration towers, linked characters, and twist-ring valuations (`LiftingRing` 4,326 lines, `Classicality` 1,400 lines, `LinkedCharacters` 1,081 lines, `TwistRings` 1,023 lines, `TameLevel` 899 lines, `WordAlgebra` 759 lines, `PrincipalSeries` 644 lines, `DirectSummands` 564 lines, `IwasawaQuotients` 477 lines, `Twists` 448 lines, `HeckeEigensystems` 284 lines).

**Main objects.**
- `ArtinAllFields.GaloisLifts.Fn.Tower` (`ArtinConjecture.AllFields.Lifts.PrincipalSeries.Defs:10`): inductive predicate `Tower M m V φ` asserting that an endomorphism $\varphi \in \mathrm{End}_{\Lambda[G]}(V)$ factors in $m$ split-cokernel steps through finite direct sums of a fixed principal-series/reference module $M$. *Comparison:* finite $M$-resolvability filtration for Hecke-equivariant operators on induced modules.

**Main theorems.**
- `ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.CongruenceSubgroupHomology.homology` (`ArtinConjecture.AllFields.Lifts.Classicality.Control.CongruenceSubgroupHomology:160`): for every compact open subgroup $U \le \mathrm{GL}_N(\mathbb{A}_K^\infty)$ and finitely generated $O$-module $W$ with action of the arithmetic congruence subgroup $\mathrm{GL}_N(K) \cap U$, the group homology $H_n(\mathrm{GL}_N(K) \cap U, W)$ is a finitely generated $O$-module in every degree $n$.
- `ArtinAllFields.GaloisLifts.exists_slots` (`...Lifts.HeckeEigensystems.RamifiedClasses:26`): produces auxiliary ramified-character slots separating Frobenius and tame-inertia eigenvalues at null primes in characteristic $p$.

**Links.**
- *Imports out (edges):* `T264 AllFieldsProofs.AutomorphicForms` (31), `T391 AllFieldsProofs.LieTheory` (23), `T193 AllFields.GaloisPoints` (22), `T281 AllFieldsProofs.HomologicalAlgebra` (16), `T388 AllFieldsProofs.RepresentationTheory` (16), `T346 AllFieldsProofs.HeckeAlgebras` (16), `T449 AllFields.Monodromy` (13), `T125 AllFields.PatchedComplexes` (12), `T335 AllFields.Assembly` (10).
- *Imported by (edges):* `T011 AllFields.EveryField` (14), `T108 AllFields.SphereSpectrum` (6), `T052 AllFieldsProofs.EveryField` (3), `T195 AllFieldsProofs.PatchedComplexes` (1).
- *Declaration reach:* 663 / 1,507 declarations reached from Exit EF (`83 / 98` modules).

**Results fed.** Supplies classicality control (`ClassicalControl`), lifting rings, and `HasLadders` definitions to `T108` and `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T322 `ArtinConjecture.AllFields.RigidSpaces` (40 files, 7,052 lines, 787 declarations)

**What it builds.** Develops Riesz spectral projectors, finite-slope/ordinary summand decompositions, étale unique lifting (`RelPerf.Lifts`), coefficient-change functors, and ultraproduct stability of Riesz cuts (`RieszPowers`, `Summand` 1,181 lines, `RieszProjector` 718 lines, `Etale` 652 lines, `Stalk` 616 lines, `Riesz` 614 lines, `OperatorQuotient` 599 lines, `ChangeOfCoefficients` 266 lines) for compact/potentially compact operators ($U_p$-type endomorphisms) on chain complexes over complete local and ultraproduct rings.

**Main objects.**
- `ArtinAllFields.OperatorCalculus.CoefficientChange` (`ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients.Basic:29`) and `RelPerf.Lifts` (`...Etale.UniqueLifting:14`): semilinear base-change functors on operator complexes and formally étale unique-lifting morphisms composed transitively across nilpotent/adic thickenings. *Comparison:* algebraic Buzzard–Coleman Riesz projector calculus formulated directly over Noetherian local rings and their ultraproducts (`UltraRing`) without rigid-analytic Tate/Berkovich spaces despite the folder name `RigidSpaces`.

**Main theorems.**
- `ArtinAllFields.OperatorCalculus.isMove_ultra`, `IsMove.sharp`, `IsMove.cuts`, and `Defines.move` (`ArtinConjecture.AllFields.RigidSpaces.RieszPowers:23, 32, 35, 47`): a Riesz decomposition and rank-$r$ generalized eigenspace cut of an operator $z \in \mathrm{End}(Y)$ modulo the maximal ideal $\mathfrak{m}_B$ lifts cleanly along `ultra x` to the power sequence `pows z` over the ultraproduct ring, preserving rank, direct-sum splitting, and the cut-out Hecke ideal.

**Links.**
- *Imports out (edges):* `T221 SolubleLayers.Algebra` (18), `T367 AllFieldsProofs.RigidSpaces` (14), `T146 SolubleLayers.SelmerGroups` (4), `Mathlib` (2), `T048 ForMathlib` (1).
- *Imported by (edges):* `T011 AllFields.EveryField` (55), `T125 AllFields.PatchedComplexes` (43), `T096 AllFields.EisensteinDivisor` (18), `T367 AllFieldsProofs.RigidSpaces` (11), `T052 AllFieldsProofs.EveryField` (10), `T149 AllFields.BaseChange` (9), `T364 AllFields.CharacterSpaces` (9), `T108 AllFields.SphereSpectrum` (8), `T335 AllFields.Assembly` (5).
- *Declaration reach:* 739 / 787 declarations reached from Exit EF (`40 / 40` modules).

**Results fed.** Supplies the Riesz operator-summand calculus used across `T125`, `T108`, `T364`, `T096`, and `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T364 `ArtinConjecture.AllFields.CharacterSpaces` (30 files, 4,788 lines, 460 declarations)

**What it builds.** Constructs the formal/adic character-torus spaces $\mathrm{Pt}\,O\,(S.\mathrm{Tor}\,N)\,R$, localized adic completions, $p$-étale coordinates and derivations on sheets, level-lowering projections, and Part I of the patched sheet theory (`Ends.PartI.theory : D.theory.ComplexesTheorems`, `Ends.ModulesToSheet`), turning patched module data `Ends E O` into a concrete `Theory E O` satisfying `ComplexesTheorems`.

**Main objects.**
- `ArtinAllFields.Sheet.IsCoord` and `Sheet.IsDer` (`ArtinConjecture.AllFields.CharacterSpaces.EtaleCoordinates:16, 83`): $p$-étale coordinate tuples (`PEtale p`) and derivations at local character-sheet points, stable under étale base change. *Comparison:* formal power-series chart coordinates on weight/character spaces $\mathrm{Hom}_{\mathrm{cts}}(S.\mathrm{Tor}\,N, R^\times)$.

**Main theorems.**
- `ArtinAllFields.Ends.PartI.theory_atLevel`, `Ends.PartI.theory`, and `Ends.PartI.exists_theory` (`ArtinConjecture.AllFields.CharacterSpaces.Ends.ModulesToSheet:8, 47, 59`): given `P : D.PartI` for `D : Ends E O`, proves `D.theory.AtLevel S (n + 1)` at every large level $S$ and rank $n+1$ (including flatness over torsion group algebras, Eisenstein Hecke polynomial factorization `eis`, and Katz measure existence/compatibility `exists_katz`, `katz_eis`, `katz_conj`), concluding `D.theory.ComplexesTheorems ∧ D.Gives D.theory`.
- `ArtinAllFields.CharacterSpaces.exists_lift` (`...CharacterSpaces.Basic:60`): lifts a sheet point $x : \mathrm{Pt}\,O\,(S.\mathrm{Tor}(n+1))\,R$ along any surjection $g : R' \twoheadrightarrow R$ of complete Noetherian local rings to a sheet point $x'$ with prescribed lifts $t_j \in R'$ of the chart coordinates $x.\mathrm{chr}(a_j) - 1$.

**Links.**
- *Imports out (edges):* `T322 AllFields.RigidSpaces` (9), `T221 SolubleLayers.Algebra` (7), `T449 AllFields.Monodromy` (5), `T081 AllFields.Complexes` (4), `T149 AllFields.BaseChange` (4), `T048 ForMathlib` (3), `Mathlib` (1).
- *Imported by (edges):* `T096 AllFields.EisensteinDivisor` (39), `T125 AllFields.PatchedComplexes` (30), `T011 AllFields.EveryField` (15), `T149 AllFields.BaseChange` (9), `T195 AllFieldsProofs.PatchedComplexes` (4), `T108 AllFields.SphereSpectrum` (3).
- *Declaration reach:* 448 / 460 declarations reached from Exit EF (`30 / 30` modules).

**Results fed.** Proves Part I (`ComplexesTheorems`) for `T125` (`isReal`), `T149` (`partII`), and `T096` (`partIII`) $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T448 `ArtinConjecture.AllFields.PadicFamilies` (11 files, 2,060 lines, 273 declarations)

**What it builds.** Proves Noetherianity of the rigid generic-fibre ring `Fn E A` ($A$ a complete Noetherian local $\mathcal{O}_E$-algebra with finite residue field, `GenericFibre` 935 lines), basic properties of crystalline refined-pair characters via Iwahori Eichler–Shimura laws (`RefinedPairs` 834 lines), and auxiliary-prime local cocycle systems for soluble obstructions (`Soluble` 291 lines).

**Main objects.**
- `ArtinAllFields.SL.RigidGenericFibre.Aux.IsOver` (`ArtinConjecture.AllFields.PadicFamilies.GenericFibre.Noetherian:10`): inductive predicate characterizing elements of `Fn E A` (the $p$-adic generic-fibre algebra $A \hat{\otimes}_{\mathcal{O}_E} \overline{\mathbb{Q}}_p$-type function ring) defined over a finite subextension $C/\mathbb{Q}_p$. *Comparison:* finite-field-of-definition filtration on completed generic fibres of formal deformation rings (as in Kisin's crystalline lifting rings).
- `ArtinAllFields.SL.SolubleObstruction.IsSys` (`...PadicFamilies.Soluble.Obstruction.AuxiliaryPrimes:88`): locally constant affine 1-cocycle system $z(gh) = b(g) + A(g) z(h)$ on $F.G$ with $A(g) \equiv I \pmod{\mathfrak{m}_R}$. *Comparison:* residual affine Galois cohomology system for soluble obstruction killing.

**Main theorems.**
- `ArtinAllFields.SL.RigidGenericFibre.fg_of_generic` and `span_over_fg` (`ArtinConjecture.AllFields.PadicFamilies.GenericFibre.Noetherian:45, 111`): ideals of `Fn E A` generated over a finite extension $C/\mathbb{Q}_p$ are finitely generated, and prime ideals of `Fn E A` are finitely generated (via coordinate linear functionals `exists_coords` and finite-extension descent `exists_over`), establishing Noetherianity of `Fn E A`.

**Links.**
- *Imports out (edges):* `T027 Reciprocity.RegularWeight.PadicHodgeTheory` (11), `T007 Functoriality.SmallRank.GaloisRepresentations` (3), `T221 SolubleLayers.Algebra` (3), `T054 Functoriality.SmallRank.PadicHodgeTheory` (2), `T193 AllFields.GaloisPoints` (2), `T015`, `T132`, `T449` (1 each).
- *Imported by (edges):* `T109 AllFieldsProofs.CrystallineLifting` (5), `T076 AllFieldsProofs.RankInduction` (1), `T011 AllFields.EveryField` (1).
- *Declaration reach:* 147 / 273 declarations reached from Exit EF (`11 / 11` modules).

**Results fed.** Feeds `T109` (`CrystallineLifting`), `T076` (`RankInduction`), and `T011` (`EveryField`) $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T449 `ArtinConjecture.AllFields.Monodromy` (13 files, 1,990 lines, 478 declarations)

**What it builds.** Foundational field, prime, level, ray-class, character-torus, and conjugation definitions for `ArtinAllFields`: defines the poset `Fld E` of limit fields over an imaginary quadratic datum `E : ImagQuad p` ($p \neq 2$), orbits of places (`Fld.Prime`), levels `Fld.Lev` and their deep order `DeepLE`, level class groups `LevelClassGroup`, $N$-fold character tori `S.Tor N`, seed and regular points, and Galois conjugation invariance across conjugate fields $F, F' \in \mathrm{Fld}\,E$. (Note: despite the folder name `Monodromy`, its contents are the foundational field/level/torus/seed-point definitions of `ArtinAllFields`, not Weil–Deligne $N$-monodromy operators.)

**Main objects.**
- `ArtinAllFields.Fld`, `Fld.F1`, `Fld.Prime`, and `Fld.Lev` (`ArtinConjecture.AllFields.Monodromy.Basic:4, 24, 26, 43`): `Fld E` packages a limit field $K \le E.E$ at an odd prime $p \neq 2$ such that $p \mid \varepsilon_p(g) - 1$ for all $g \in K$; `F.q` is the highest power $p^m$ dividing $\varepsilon_p(g)-1$ on $K$, `F.dε` and `F.σ : F.G → ZMod p` extract the leading cyclotomic derivative modulo $p$, and `F.F1` requires every place above $p$ to have a decomposition element $g$ with `F.σ g ≠ 0`; `F.Prime` is the orbit quotient of `Place p` under $F.G$; `F.Lev` packages an $F$-stable ramification place set $S$ with its ray-class quotient `LevelClassGroup := ArtinSoluble.Cl F.G S.set`. *Comparison:* limit-Galois presentation of finite extensions of an imaginary quadratic field containing $\mu_p$, tracking exact cyclotomic ramification depth $q = p^m$ and ray-class quotients inside a universal ambient Galois group $\mathbb{G}_p$.

**Main theorems.**
- `ArtinAllFields.Fld.Lev.DeepLE.trans` (`ArtinConjecture.AllFields.Monodromy.Lemmas:182`) and conjugation invariance theorems `isSeedPt`, `near`, `isRegularPt`, `ratios` (`...Monodromy.Conjugation:136, 138, 140, 157`): `DeepLE` is transitive on `F.Lev`, and Galois conjugation in $E.E$ between $S$ (on $F$) and $S'$ (on $F'$) preserves seed points, nearness of torus points, regular points, and character-ratio ideals.

**Links.**
- *Imports out (edges):* `T221 SolubleLayers.Algebra` (5), `T146 SolubleLayers.SelmerGroups` (3), `T070 SolubleLayers.CharacterMainConjecture` (2), `T149`, `T125`, `Mathlib` (1 each).
- *Imported by (edges):* `T011 AllFields.EveryField` (66), `T124 AllFieldsProofs.BaseChange` (63), `T096 AllFields.EisensteinDivisor` (32), `T125 AllFields.PatchedComplexes` (24), `T149 AllFields.BaseChange` (17), `T193 AllFields.GaloisPoints` (16), `T232 AllFields.Lifts` (13), `T108 AllFields.SphereSpectrum` (10), `T081 AllFields.Complexes` (6), `T364 AllFields.CharacterSpaces` (5).
- *Declaration reach:* 461 / 478 declarations reached from Exit EF (`13 / 13` modules).

**Results fed.** Base vocabulary of nearly every `AllFields` and `AllFieldsProofs` topic $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

### 4.2 `ArtinConjecture.SolubleLayers` (16 topics, 4,150 files, 558,412 lines)

`SolubleLayers` carries out Stage 2 (namespaces `ArtinSoluble` and `ComplementsTheory`), extending strong Artin, automorphic induction, and base change from fields Galois over $\mathbb{Q}$ (`Stage 1`) to every *layer* (`ArtinSoluble.Main.Wide.IsLayer F`: a number field $F$ lying below a Galois extension $N/F_0$ of a totally real field $F_0$ with $\mathrm{Gal}(N/F)$ solvable). Its theorem `ArtinSoluble.L.heads : ArtinGalois.Head.Main ∧ Main.Wide.Head` (`T234`, `Complements.LinearMethod.MainTheorems:13`) closes both Stage 1 and Stage 2 via the *linear method* (`T016`, 223,942 lines), supported by the character Iwasawa main conjecture (`T070`), cohomological automorphic forms (`T087`), Kronecker–Sczech zeta cocycles and complex-torus theta functions (`T103`, Exit Chow), Fitting ideals of Selmer/Hecke families (`T117`), classical local/global Galois and class-field theorems (`T121`), Poitou–Tate Selmer bundles (`T146`), canonical twist polynomials (`T162`), Iwasawa and complete-local algebra (`T221`), $p$-adic stationary-phase periods (`T222`), boundary-ring crystalline conditions (`T289`), the Stage 2 assembly and Exit Layers (`T334`), anticyclotomic Grassmann/Wick Lagrangians (`T385`), affine Grassmannian/Gaussian minor forms (`T492`), and the `chain%` metaprogramming tactic (`T568`).

#### T222 `ArtinConjecture.SolubleLayers.PadicPeriods` (89 files, 13,480 lines, 1,671 declarations)

**What it builds.** Proves $p$-adic stationary-phase asymptotic expansions and character period theorems (`PadicPeriodTheoremForCharacter p`, `StationaryPhase.Main`) comparing $p$-adic Galois/crystalline cocycle evaluations along high-$p$-power character twists $\theta(\ell, n)\chi$ near a boundary ultraproduct ring `Boundary p C` ($p \ge 7$) with bounded multivariate formal power series over `B.F`.

**Main objects.**
- `ArtinSoluble.P.PadicPeriodTheoremForCharacter` and `P.Statement` (`ArtinConjecture.SolubleLayers.PadicPeriods.Statement:3, 18`): for a prime $p \ge 7$, positive integer $f$, normed $\mathbb{Q}_p$-field $C$, boundary datum `B : Boundary p C`, finite-index subgroup $H \le \Gamma_p$ of index $f \cdot r$, homomorphism $\pi : \Gamma_p \to (\sigma \to \mathbb{Z}_p)$ with $\sum_{i \in \sigma} \ell_i \pi(g)_i = \log\varepsilon_p(g)$ on $H$, and character $\mu : \Gamma_p \to \mathbb{Q}_p^\times$, asserts the existence of bounded formal power series $h(c, \nu, j) \in B.F[[X_i : i \in \sigma]]$ and invertible period matrices $g(\nu) \in \mathrm{GL}_r(B.F)$ whose boundary values `B.Takes atTop` interpolate graded linear functionals $\kappa_n(c(\theta(\ell,n)\chi))$ as $n \to \infty$; `P.Statement p` bundles clauses `P2_3`, `P8_2`, `P8_3`, `P9_2`, and `P10_1c`. *Comparison:* $p$-adic stationary-phase / Perrin-Riou–Coleman logarithmic period interpolation along wild character twists in an ultraproduct boundary field $B.F$.

**Main theorems.**
- Stationary-phase kernel and period interpolation theorems (`ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Main`, discharging `P.Statement p` for $p \ge 7$): evaluates oscillatory $p$-adic Gauss/stationary-phase sums `Phase.LT.ker` in the $n \to \infty$ limit along `B.θ ℓ n * χ` in terms of invertible boundary period matrices $g(\nu) \in \mathrm{GL}_r(B.F)$ and bounded power series $h$.

**Links.**
- *Imports out (edges):* `T048 ForMathlib` (12), `T146 SolubleLayers.SelmerGroups` (5), `Mathlib` (4), `T054 Functoriality.SmallRank.PadicHodgeTheory` (4), `T132`, `T087`, `T103`, `T016` (2 each).
- *Imported by (edges):* `T070 SolubleLayers.CharacterMainConjecture` (68), `T109 AllFieldsProofs.CrystallineLifting` (45), `T016 SolubleLayers.LinearMethod` (18), `T289 SolubleLayers.BoundaryPoints` (15), `T119 GaloisFields.PadicHodgeTheory` (14), `T087 SolubleLayers.AutomorphicForms` (13).
- *Declaration reach:* 1,492 / 1,671 declarations reached from Exit EF (`84 / 89` modules).

**Results fed.** Feeds `T070` (`CharacterMainConjecture`), `T289` (`BoundaryPoints`), `T109` (`CrystallineLifting`), and `T016` (`LinearMethod`) $\to$ `T234` $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T234 `ArtinConjecture.SolubleLayers.Complements` (209 files, 12,802 lines, 548 declarations)

**What it builds.** Completes the assembly of the linear method (`LinearMethod` 12,710 lines, `Main` 63 lines, `ZetaCocycles` 29 lines) over large scalar extensions, constructing the zeta-operator instances (`Op.nonempty_zeta`), family base-change ascent (`LimitFormBaseChange`), and fixed-prime inputs (`Fam.Source.input`, `Fix.input`) to prove the joint Stage 1 + Stage 2 theorem `ArtinSoluble.L.heads`.

**Main objects.**
- `ArtinSoluble.L.Fam.Source.input` (`ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Statement:16`): turns a family `Source D.B` into the two-point evaluation datum `Fam.Input D (𝔰.values D.basic) (𝔰.values .one)` consumed by the linear-method middle step `L.middleAt`. *Comparison:* internal assembly adapter connecting `T016` family sources to `T334` partner hypotheses.

**Main theorems.**
- `ArtinSoluble.L.Op.nonempty_zeta` (`ArtinConjecture.SolubleLayers.Complements.LinearMethod.ZetaOperator.Existence:24`): for $N > 0$, periods $\mathfrak{p} : \mathrm{Periods}\,Q$, and frame $X : \mathrm{Frame}\,Q\,K\,\mathcal{K}$, constructs a zeta-operator datum `Nonempty (Zeta F N 𝔭 X)`.
- `ArtinSoluble.L.heads` (`...Complements.LinearMethod.MainTheorems:13`):
  $$\mathrm{ArtinGalois.Head.Main} \;\wedge\; \mathrm{ArtinSoluble.Main.Wide.Head},$$
  proving `LLC`, `ArtinAll`, `DedekindAll`, and strong Artin, automorphic induction, and base change over all Galois extensions of $\mathbb{Q}$ and over all soluble layers `IsLayer F` by applying `Main.Wide.heads` (`T334`) to `Main.Partner.A` and `Partner.B_linear`.

**Links.**
- *Imports out (edges):* `T016 SolubleLayers.LinearMethod` (204), `T334 SolubleLayers.Main` (4), `T048 ForMathlib` (1), `T103 SolubleLayers.ZetaCocycles` (1).
- *Imported by (edges):* `T011 AllFields.EveryField` (3, supplying `ArtinSoluble.L.heads.1` and `Top.closed`), `T264 AllFieldsProofs.AutomorphicForms` (1).
- *Declaration reach:* 495 / 548 declarations reached from Exit EF (`197 / 209` modules).

**Results fed.** Directly imported by `ArtinConjecture.AllFields.EveryField.Assembly` (`ArtinSoluble.L.heads.1` gives the first conjunct of `EF.heads`, and `Top.closed` gives the Stage 2 base for `Top.main`) $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T289 `ArtinConjecture.SolubleLayers.BoundaryPoints` (55 files, 9,130 lines, 1,033 declarations)

**What it builds.** Constructs ultraproduct Gauss-norm boundary rings (`BoundaryRing` 2,760 lines) over $p$-adic character polydiscs and proves that jet evaluations of $p$-adic Hecke/Galois families at boundary points are locally crystalline (`ArtinSoluble.D.Statement`) via moment translations of zeta cocycles (`LocalPairing.MomentBoundaryValues`).

**Main objects.**
- `ArtinSoluble.D.BoundaryPointRing.val` and `Over.ring` (`ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Defs:57, 64`): evaluates the Gauss norm of character-analytic functions along a sequence $x : \mathbb{N} \to O.\mathrm{Pt}$ at the non-principal ultrafilter `hyperfilter ℕ`, defining a real-valued non-archimedean seminorm and bounded subring on `O.Pt → Chars p σ → B.F`. *Comparison:* Berkovich/Shilov boundary seminorm on $p$-adic character polydiscs realized via an explicit ultrafilter limit of Gauss norms.
- `ArtinSoluble.D.Statement` (`...BoundaryPoints.Statement:4`): for a family $Y : \mathrm{Fam}\,D$ over a field tower $D : \mathrm{Fields}\,p$, asserts that for every jet $A : Y.\mathrm{Jet}$, the local matrix representation $Y.\mathrm{rep}(D.\mathrm{low}, A.x) \circ D.\mathrm{low.loc}(1)$ restricted to $D.\mathrm{low}.H(1)$ satisfies `P.IsCrys` (crystallinity in the sense of `T222`). *Comparison:* generic-fibre / Shilov-boundary crystallinity propagation condition for $p$-adic families of Galois representations.

**Main theorems.**
- `ArtinSoluble.D.hol_val`, `jet_raw_eq_moment_translate`, and `unit_mul_jet_raw_mem_boundaryValues` (`ArtinConjecture.SolubleLayers.BoundaryPoints.LocalPairing.MomentBoundaryValues:217, 254, 289`): proves holomorphy of twisted zeta-cocycle evaluations on character domains $\mathcal{T}.X(\tau)$, expresses raw jet cocycles as moment translates against dual probe characters, and shows that after multiplying by an invertible jet period `unit Z 𝒯 A ξ n` the values lie in the crystalline boundary-value subring, yielding `D.Statement`.

**Links.**
- *Imports out (edges):* `T222 SolubleLayers.PadicPeriods` (15), `T221 SolubleLayers.Algebra` (13), `T146 SolubleLayers.SelmerGroups` (13), `T117 SolubleLayers.FittingIdeals` (7), `T048`, `T070` (3 each), `Mathlib`, `T385` (1 each).
- *Imported by (edges):* `T016 SolubleLayers.LinearMethod` (18), `T334 SolubleLayers.Main` (9), `T103 SolubleLayers.ZetaCocycles` (6), `T070`, `T087`, `T385` (3 each).
- *Declaration reach:* 764 / 1,033 declarations reached from Exit EF (`51 / 55` modules).

**Results fed.** Feeds `T016` (`LinearMethod`) and `T334` (`SolubleLayers.Main`) $\to$ `T234` $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T385 `ArtinConjecture.SolubleLayers.Lagrangians` (27 files, 3,916 lines, 593 declarations)

**What it builds.** Develops exterior/Grassmann algebra Wick-contraction systems (`WickSystems`), anticyclotomic CM settings with complex-conjugation involution $c$ satisfying $c \cdot \gamma(g) = \gamma(g)^{-1}$ and $8 \mid r_2$ (`Setting`, `Statement`), unitary orbit localization formulas (`LocalisationFormula`), and reciprocity of Katz series across totally real sublayers (`KatzSeries.OverLayer`).

**Main objects.**
- `ArtinSoluble.T.Setting` (`ArtinConjecture.SolubleLayers.Lagrangians.Statement:9`): for $p \ge 7$ (with primes above $2$ split in `B.E`), packages a limit field $K \le B.E$ containing $\mu_{p^m}$ ($m \ge 1$), an outer involution $c \notin B.E$ with $c^2 \in K$ and $\varepsilon_p(c) \equiv -1 \pmod{p^m}$, divisibility $8 \mid \#\{\sigma \in \mathbb{G}_p/K : c^{-1}\sigma^{-1}\mathrm{conj}\,\sigma \notin K\}$, a square root `half` of $\varepsilon_p$ on $K$, a split level $S$, inert marked deep primes $q_i$, and an anticyclotomic torsion-free finite $\mathbb{Z}_p$-quotient $\gamma : K \twoheadrightarrow \Gamma$ ($\gamma(cgc^{-1}) = \gamma(g)^{-1}$) on which the tame inertia generators $\tau(q_i)$ form a $\mathbb{Z}_p$-free family. *Comparison:* anticyclotomic/self-dual CM Taylor–Wiles–Kurihara setting where local Selmer subspaces form Lagrangian submodules of local cohomology and exterior-algebra Kolyvagin/Kurihara determinants apply.
- `ArtinSoluble.T.gen` and `T.coeff` (`...Lagrangians.WickSystems:25, 27`): generators and basis-monomial coordinate equivalence $\bigwedge_R(R^\iota) \simeq_R (\mathrm{Finset}\,\iota \to R)$ for Wick determinant/Pfaffian expansions. *Comparison:* standard finite-dimensional exterior algebra in monomial coordinates.

**Main theorems.**
- `ArtinSoluble.T.value_eq` (`ArtinConjecture.SolubleLayers.Lagrangians.LocalisationFormula:154`) and `OverLayer.exists_recip` (`...Lagrangians.KatzSeries.OverLayer:37`): `value_eq` evaluates unitary-group orbit pairings on tensor products over even-cardinality probe sets $J \subseteq Q$ modulo $n$; `exists_recip` transfers one-form Katz measures (`OneFormMeasureTheorem B`) and Hecke polynomial matching across totally real sublayers $L.K = D'.K \le D.K$.

**Links.**
- *Imports out (edges):* `T103 SolubleLayers.ZetaCocycles` (7), `T221 SolubleLayers.Algebra` (6), `T146 SolubleLayers.SelmerGroups` (3), `T289 SolubleLayers.BoundaryPoints` (3), `Mathlib`, `T048`, `T117` (2 each).
- *Imported by (edges):* `T334 SolubleLayers.Main` (5), `T024`, `T289`, `T162`, `T098` (1 each).
- *Declaration reach:* 433 / 593 declarations reached from Exit EF (`22 / 27` modules).

**Results fed.** Feeds `T334` (`SolubleLayers.Main`) and `T162` (`TwistPolynomials`) $\to$ `T016`/`T234` $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T492 `ArtinConjecture.SolubleLayers.GaussianForms` (7 files, 1,029 lines, 76 declarations)

**What it builds.** Proves an algebraic characterization of Grassmannian/determinantal minor forms (`ArtinSoluble.Lin.IsForm`) on block-structured matrices $w \in \mathrm{Matrix}(m, n, K)$ over a characteristic-zero field $K$: any function $g$ that is affine along every rank-one perturbation $w + t\, x y^{\mathsf{T}}$ supported in a single row/column block (`Blk r c`) agrees on all block matrices with a Grassmannian minor form $F$, stable under affine matrix sandwiches $w \mapsto A + P w Q$. (Note: despite the name `GaussianForms`, these are algebraic Grassmannian/Plücker multilinear minor polynomials on matrices, not analytic $e^{-\pi \|x\|^2}$ Gaussians.)

**Main objects.**
- `ArtinSoluble.Lin.Blk` and `Lin.IsForm` (`ArtinConjecture.SolubleLayers.GaussianForms.GrassmannianForms:12, 23`): `Blk r s w` means $w_{ij} = 0$ whenever $r(i) \neq s(j)$ (block-diagonal support with respect to row/column labels $r, s$); `IsForm f` is the class of polynomial functions on $m \times n$ matrices generated by affine-shifted determinants/minors, closed under `w ↦ f (A + P * w * Q)` (`IsForm.comp`). *Comparison:* polynomial functions in the affine Plücker/principal-minor span of a matrix space (the determinantal representation class of multi-affine polynomials).

**Main theorems.**
- `ArtinSoluble.Lin.minor` and `Lin.exists_isForm` (`ArtinConjecture.SolubleLayers.GaussianForms.AffineMinors:110, 161`): over a characteristic-zero field $K$, if $g : \mathrm{Matrix}(m,n,K) \to K$ satisfies $g(w + t\, x y^{\mathsf{T}}) = g(w) + t\bigl(g(w + x y^{\mathsf{T}}) - g(w)\bigr)$ for every block index $a$ and vectors $x, y$ supported on $r^{-1}(a), c^{-1}(a)$, then there exists $F$ with `IsForm F` such that $g(w) = F(w)$ for all $w$ satisfying `Blk r c w`.

**Links.**
- *Imports out (edges):* `Mathlib` (1).
- *Imported by (edges):* `T016 SolubleLayers.LinearMethod` (8), `T162 SolubleLayers.TwistPolynomials` (1).
- *Declaration reach:* 54 / 76 declarations reached from Exit EF (`5 / 7` modules).

**Results fed.** Algebraic minor-recognition lemma for `T162` (`TwistPolynomials`) and `T016` (`LinearMethod`) $\to$ `T234` $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T568 `ArtinConjecture.SolubleLayers.Core` (1 file, 188 lines, 15 declarations)

**What it builds.** Implements in a single Lean 4 metaprogramming file (`ArtinConjecture.SolubleLayers.Core.Chain`) the custom `chain% [lem₁, lem₂, ...]` term elaborator used in assembly modules across `SolubleLayers` and `AllFields` (such as `EveryField.Assembly.ArtinTheorems:a01`) to saturate forward-chaining implications and structure-field projections/constructors automatically up to depth 400.

**Main objects.**
- `ArtinSoluble.Chain.parts`, `heads`, `extract`, `solve`, `learn`, `saturate`, and `lacks` (`ArtinConjecture.SolubleLayers.Core.Chain:30–148`): `MetaM` routines that decompose `And` and library `structure` types into non-dependent field arrays (`parts`), index head constants (`heads`), saturate a pool of supplied theorem proofs by forward implication and structure unpacking (`learn`, `saturate`), and recursively assemble the target `Prop` term (`solve`, reporting missing subgoals via `lacks`). *Comparison:* bespoke forward-chaining Horn/structure-clause proof-assembly tactic in `Lean.Meta`, purely organizational and introducing no axioms.

**Main theorems.** None (pure `MetaM` tactic/elaborator infrastructure; 8 of its 15 `def`s are invoked during elaboration of assembly theorems on the Exit EF route).

**Links.**
- *Imports out (edges):* `Lean` (1).
- *Imported by (edges):* `T016 SolubleLayers.LinearMethod` (12, and re-exported to `T011`).
- *Declaration reach:* 8 / 15 declarations reached from Exit EF (`1 / 1` module).

**Results fed.** Elaborates large hypothesis-wiring theorems such as `ArtinAllFields.EF.Top.a01` in `T011` and linear-method assemblies in `T016` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T016 `ArtinConjecture.SolubleLayers.LinearMethod` (1,773 files, 223,942 lines, 23,956 declarations)

**What it builds.** The main engine of Stage 2 ("the linear method", namespace `ArtinSoluble.L`), proving the partner hypothesis `Main.Cond.linear` (`LinearMethod.MainTheorems:4`) that upgrades Stage 1 (`GaloisFields`) to soluble layers (`T234`/`T334`). Its 25 subfolders build:
- $p$-adic Banach multivector interpolation over perfectoid/Berkovich character polydiscs (`PerfectoidPolydiscs` 33,724 lines, `Multivectors` 17,975 lines, `Bundles` 9,916 lines, `LeadingForms` 1,612 lines);
- block decompositions, zeta operators, boundary rings, and boundary vectors (`Blocks` 22,363 lines, `ZetaOperator` 21,310 lines, `BoundaryRing` 9,266 lines, `BoundaryVectors` 8,784 lines);
- local highest-weight models, crystalline sites and jet comparisons, Galois representation slices, purity of leading arcs, and patched families (`LocalModel` 5,559 lines, `Crystalline` 17,517 lines, `GaloisRepresentations` 15,999 lines, `Purity` 12,770 lines, `Families` 11,135 lines, `Characters` 9,239 lines, `Slice` 7,988 lines, `FixedPrimes` 4,745 lines, `PatchedFamilies` 3,912 lines, `RelativeCycles` 1,439 lines, `Rigidity` 1,311 lines, `FamilySlices` 1,052 lines, `KuriharaNumbers` 1,012 lines, `Assembly` 1,923 lines).

**Main objects.**
- `ArtinSoluble.Main.Cond.linear` (`ArtinConjecture.SolubleLayers.LinearMethod.MainTheorems:4`): instantiates the abstract Stage 2 family condition `Main.Cond` by `L.Linear d8`. *Comparison:* top-level predicate encapsulating the linear-method $p$-adic family interpolation and slice-automorphy argument for soluble layers.
- `ArtinSoluble.L.BerkovichSpaces.etaForms` and `HasMultivector` (`...LinearMethod.PerfectoidPolydiscs.Statement:7, 10`): for a curve model $F : \mathrm{Model}\,\mathfrak{E}\,K$ over a finite extension $K/\mathbb{Q}_p$, weight $\mathcal{V} : \mathrm{Weight}\,N$, and frame `Fr`, `etaForms` cuts out $\mathbb{C}_p$-linear functionals $Z$ on `Multivectors.EndValuedBanachSpace F 𝒱` valued in a finite-dimensional complete local $\mathbb{C}_p$-Banach algebra $A$ satisfying the $\eta$-eigencharacter law at finite level; `HasMultivector` asserts that for smooth generic characters $\eta : \mathrm{Fin}\,N \to K^\times \to A^\times$ twisted by the highest weight $m$ of $\mathcal{V}$, there exists a transfer operator $z$ interpolating all `etaForms` across levels $c$ such that $Z(F.\mathrm{tM}\,s\,\mathcal{V}\,\chi\,\Phi) = \zeta \cdot \bigl(\prod_i \mathcal{V}.\mathrm{fact}(w_i(\chi))\bigr) \cdot z(\chi, Z, \mathrm{exp})$ with $\zeta \in A^\times$ whenever $\Phi$ is a unit function for $\eta$. *Comparison:* $p$-adic overconvergent/perfectoid multivector $L$-value / Whittaker-period interpolation across locally algebraic weight characters on $\mathrm{GL}_N(K)$ (note: despite `PerfectoidPolydiscs` and `BerkovichSpaces` in the identifiers, the statement is formulated directly on $\mathbb{C}_p$-Banach algebras `EndValuedBanachSpace` and continuous character spaces `Chars Kˣ ℂ_[p]`).
- `ArtinSoluble.L.CharacterCase.Places` and `Ground` (`...LinearMethod.Characters.Statement:23, 33`): CM biquadratic base data `B : Base p` splitting the local embeddings of each prime above $p$ into conjugate halves `Bool × Fin (a v)` over a limit ground field $K$ containing $\mu_p$. *Comparison:* ordinary CM half-system decomposition at $p$ for character-case main conjectures.

**Main theorems.**
- `ArtinSoluble.L.Crys.Geo.Has.isRep` and `Site.Comp.std_start` (`ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Main:15, 22`): geometric crystalline data `X : Geo S` containing $\rho : G_{\mathbb{Q}_p} \to \mathrm{Matrix}(\nu,\nu,A)$ over a jet algebra `IsJet C A` satisfy `S.IsRep ρ`, and two site comparisons $M, N$ satisfy diagonal gauge-equivalence modulo $\ker(\mathrm{IsJet.r})$.
- `ArtinSoluble.L.Purity₂.Site.exists_lead` (`...LinearMethod.Purity.Main:11`): under site field and arc hypotheses on $L \ge N$, proves existence and uniqueness ($\exists!\, A$) of the leading purity tensor `E.IsLead L χ w x A` by strong induction on subsets $J$ using isolating test arcs `exists_arc`.

**Links.**
- *Imports out (edges):* `T022 GaloisFields.Families` (562), `T024 GaloisFields.AutomorphicForms` (238), `T087 SolubleLayers.AutomorphicForms` (191), `T070 SolubleLayers.CharacterMainConjecture` (168), `T117 SolubleLayers.FittingIdeals` (136), `T103 SolubleLayers.ZetaCocycles` (101), `T221 SolubleLayers.Algebra` (85), `T101 GaloisFields.HeckeAlgebras` (73), `T146 SolubleLayers.SelmerGroups` (71), `T162 SolubleLayers.TwistPolynomials` (51), `T334 SolubleLayers.Main` (50).
- *Imported by (edges):* `T234 SolubleLayers.Complements` (204), `T011 AllFields.EveryField` (188), `T109 AllFieldsProofs.CrystallineLifting` (44), `T052 AllFieldsProofs.EveryField` (35), `T185 AllFieldsProofs.Operators` (31), `T166 AllFieldsProofs.Analysis` (18).
- *Declaration reach:* 22,346 / 23,956 declarations reached from Exit EF (`1,686 / 1,722` modules with declarations).

**Results fed.** Proves Stage 2 via `T234` (`ArtinSoluble.L.heads`) and supplies base/operator/crystalline machinery directly to `T011` (`EveryField`) and `T109` (`CrystallineLifting`) $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T070 `ArtinConjecture.SolubleLayers.CharacterMainConjecture` (492 files, 72,514 lines, 6,831 declarations)

**What it builds.** Proves the Iwasawa main conjecture for algebraic/Hecke characters over CM and mixed-type limit number fields (`OrdinaryMainConjecture`, `TameTorusMainConjecture`, `MixedTypes.Main`, `HolomorphicIdentity.Main`), combining Kronecker/Katz zeta cocycles (`Zeta` 26,387 lines) with explicit Coleman/Perrin-Riou local reciprocity laws (`ExplicitReciprocity` 21,674 lines), mixed-type period/Selmer comparisons (`MixedTypes` 6,420 lines), holomorphic identity / regular-point spreading (`HolomorphicIdentity` 4,369 lines, `SpreadingOut` 918 lines), and critical and deep cyclotomic twists (`DeepCyclotomicTwists` 1,671 lines, `GaloisForms` 1,620 lines, `CriticalTwists` 1,501 lines).

**Main objects.**
- `ArtinSoluble.C.Regular` and `C.flipCocycles` (`ArtinConjecture.SolubleLayers.CharacterMainConjecture.Statement:83, 88`): `Regular B` requires local genericity (`P.Generic`) at the $p$-embeddings of `B.type false`, absence of exceptional periods (`¬ P.HasBePeriod`) on `B.type true`, and vanishing tame local invariants on $S \setminus \{v \mid p\}$; `flipCocycles T` is the Selmer cocycle set with dual exponential (`KerExpStar` / `ImExp`) local conditions at embeddings over $\tau$ and $\bar{\tau}$. *Comparison:* Greenberg–Benois–Pottharst Selmer conditions for critical and ordinary Hecke characters of CM fields.

**Main theorems.**
- `ArtinSoluble.C.Ord.fe` (`ArtinConjecture.SolubleLayers.CharacterMainConjecture.OrdinaryMainConjecture:6`): deduces the Katz functional-equation/main-conjecture relation `KatzFE B` in arbitrary coefficient rings $W$ (via ultraproduct Witt subrings `Mix.exists_coef_ultra` and involution `exists_dagger`) from the one-form measure theorem `Z.OneFormMeasureTheorem B` (`T103`).
- `ArtinSoluble.C.Crit.Data.torus` (`...CharacterMainConjecture.TameTorusMainConjecture:10`): for a good CM type $t$ over a fixed field $K$ with critical weight $k$ ($k(1) + k(\mathrm{conj}) \neq 0$), Bloch–Kato/star period vector $c$, and tame torus coordinates $\gamma : \mathrm{Coords}\,L\,\sigma$ ($K \le L$), if an Iwasawa element $a$ interpolates the $L$-values `HasVal t T k (χ * ξ ∘ γ)` across all finite-order characters $\xi$, then $a = q \cdot b$ where $b$ is a twisted Selmer determinant (`C.IsTwistedSelmerDeterminant`) and $\|q(0)\| = \bigl\|\prod_i l_i (-k(\sigma_i))!\bigr\|$.

**Links.**
- *Imports out (edges):* `T103 SolubleLayers.ZetaCocycles` (88), `T222 SolubleLayers.PadicPeriods` (68), `T146 SolubleLayers.SelmerGroups` (38), `T048 ForMathlib` (24), `T221 SolubleLayers.Algebra` (23), `Mathlib` (16), `T054 Functoriality.SmallRank.PadicHodgeTheory` (13), `T016 SolubleLayers.LinearMethod` (9).
- *Imported by (edges):* `T016 SolubleLayers.LinearMethod` (168), `T103 SolubleLayers.ZetaCocycles` (43), `T011 AllFields.EveryField` (20), `T130 AllFieldsProofs.LFunctions` (18), `T081 AllFields.Complexes` (15), `T096 AllFields.EisensteinDivisor` (9), `T334 SolubleLayers.Main` (9).
- *Declaration reach:* 6,303 / 6,831 declarations reached from Exit EF (`469 / 492` modules).

**Results fed.** Supplies the character main conjecture to both Stage 2 (`T016`, `T334`) and Stage 3 (`T011`, `T081`, `T130`) $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T087 `ArtinConjecture.SolubleLayers.AutomorphicForms` (485 files, 51,024 lines, 4,374 declarations)

**What it builds.** Bridges cohomological cuspidal automorphic representations of $\mathrm{GL}_N(\mathbb{A}_E)$ over totally complex number fields $E$, Rankin–Selberg / Flicker integral periods, Katz measures on principal blocks, simplicial fans on buildings, and Chebotarev/Selmer inputs (`CuspidalCohomology`, `RankinSelberg`, `KatzMeasure`, `AutomorphicFamilies`, `PrincipalBlocks`, `SimplicialFans`, `Chebotarev`, `SelmerHypotheses`). It also proves the `ArtinSoluble.X.A12.*` analytic and Rankin–Selberg clauses (Estermann/Brumley lower bounds, convexity, Capelli spectral identities, conductor dictionaries, Euler product factorization of inner products) wired directly by `chain%` into `ArtinAllFields.EF.Top.a01` in `T011`.

**Main objects.**
- `ArtinSoluble.X.CuspidalCohomology.IsFin` and `IsCl` (`ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.Isotypic:75`, `...Main:14`): finite-part representation model $H$ of a cohomological cusp form $P$ of weight `wt` on $\mathrm{GL}_N(\mathbb{A}_E)$ whose $K_0(w,N)$-fixed vectors are eigenvectors for spherical block-diagonal Hecke operators with Satake eigenvalues `UnitaryTraceFormula.ev w N j (satR P w)`, together with its realizations in bottom-degree coefficient cohomology `cohomologyBottomDegree E N`. *Comparison:* Clozel's bottom-degree $(\mathfrak{g}, K_\infty)$-cohomology realization of regular algebraic cuspidal representations of $\mathrm{GL}_N$ over totally complex fields.

**Main theorems.**
- `ArtinSoluble.X.CuspidalCohomology.exists_fin` (`ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.Main:6`): for any totally complex number field $E$, $N > 0$, algebraic weight representation $\rho$ of $\mathrm{GL}_N(E)$ of weight `wt`, and cuspidal representation $P$ of weight `wt`, there exists a finite-part model $H$ (`IsFin P H`) such that at every level $L$ unramified outside $S$, the $P$-eigenspace in `coefficientCohomology` vanishes in all degrees $k < \mathrm{cohomologyBottomDegree}(E,N)$ and admits a canonical realization `IsCl P H s a F` in `cohomologyBottomDegree E N`.
- `ArtinSoluble.X.A12.Loc.scalar_product_eq_prod_local_integrals` and companion `X.A12.*` theorems: factorize global Rankin–Selberg / Whittaker inner products into local integrals and establish Brumley/Estermann lower bounds and conductor-epsilon dictionaries for `EF.Top.a01`.

**Links.**
- *Imports out (edges):* `T024 GaloisFields.AutomorphicForms` (175), `T023 GaloisFields.LFunctions` (146), `T022 GaloisFields.Families` (81), `T103 SolubleLayers.ZetaCocycles` (33), `T098 GaloisFields.Statements` (32), `T101 GaloisFields.HeckeAlgebras` (24), `T078 GaloisFields.PadicGroups` (22), `T222 SolubleLayers.PadicPeriods` (13).
- *Imported by (edges):* `T016 SolubleLayers.LinearMethod` (191), `T130 AllFieldsProofs.LFunctions` (22), `T011 AllFields.EveryField` (16), `T052 AllFieldsProofs.EveryField` (10), `T334 SolubleLayers.Main` (6).
- *Declaration reach:* 4,063 / 4,374 declarations reached from Exit EF (`477 / 485` modules).

**Results fed.** Feeds `T016` (`LinearMethod`) and `T011` (`EF.Top.a01` directly chains `ArtinSoluble.X.A12.*`) $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T117 `ArtinConjecture.SolubleLayers.FittingIdeals` (275 files, 33,103 lines, 3,242 declarations)

**What it builds.** Constructs $p$-adic Galois representations attached to principal Hecke/Lagrangian slices (`Slice.exists_mainRep_of_principal : Nonempty (MainRep X)`) and proves divisibility and matching between Hecke slice $\Theta$-elements and Iwasawa Fitting ideals / Selmer determinants across abelian and soluble layers (`Comparison` 4,048 lines, `Divisibility` 2,485 lines, `StrictSystems` 2,116 lines, `Slice` 1,823 lines, `CechComplexes` 1,802 lines, `HeckeFamily` 1,649 lines, `MainRepresentation` 1,389 lines, `Tower` 1,386 lines, `Layers` 1,376 lines, `ConditionAtP` 1,332 lines, `Cube` 1,238 lines, `Lagrangian` 1,004 lines).

**Main objects.**
- `ArtinSoluble.R.Setting` (`ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Defs:5`): packages a prime $p \ge 7$, an imaginary quadratic datum `E : ImagQuad p`, a tower of limit fields $F, K, K_\omega, K_1, K_c$, a character $\omega : \mathbb{G}_p \to \mathbb{Z}^\times$, and a cyclic $\mathbb{Z}/p\mathbb{Z}$-rotation `rot`, together with universal ray-class Iwasawa twists `Setting.univ`. *Comparison:* Wiles–Mazur–Kurihara Fitting-ideal setting for $p$-dimensional permutation-residual Galois deformations.
- `ArtinSoluble.R.MainRep` (`...FittingIdeals.MainRepresentation.Statement:12`): for a slice $X : \mathrm{Slice}\,D$, packages a complete Noetherian local integral domain $A$ finite/faithful over $X.\Lambda$ with identical residue field and a $p \times p$ representation $\rho : \mathrm{MatRep}\,D.\mathrm{GK}\,(\mathbb{Z}/p\mathbb{Z})\,A$ unramified outside $D.\mathrm{pR}$, trivial on $D.N$, residually equal to the permutation module `D.PermutationModuleBar`, and satisfying the main-conjecture association
  $$\mathrm{Associated}\Bigl(\mathrm{mapCoeff}(X.\Theta(t,b,S)),\; \mathrm{SelmerDeterminant}\bigl(D.\mathrm{univ}(\rho \otimes \varepsilon_p^{1/2}, b, S)\bigr)\Bigr)$$
  in $\mathrm{Iwasawa}\bigl(A, \mathrm{Cl}(D.K, S)\bigr)$ at every large $c$-stable level $S$. *Comparison:* $p$-dimensional induced/monomial residual main-conjecture Galois representation (avoiding residual irreducibility by working with the $\mathbb{Z}/p\mathbb{Z}$-permutation representation and exact Fitting-ideal/Selmer determinants).

**Main theorems.**
- `ArtinSoluble.R.Main.exists_complexes` and `Slice.exists_mainRep_of_principal` (`ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.Existence:40, 53`): over big Cohen–Macaulay Iwasawa algebras (`CA.IsBigCM`), extends Lagrangian modules to Čech/Fitting complexes `Complexes` and proves that every principal slice $X : \mathrm{Slice}\,D$ satisfying `X.Imports` admits a `MainRep X`.

**Links.**
- *Imports out (edges):* `T146 SolubleLayers.SelmerGroups` (89), `T221 SolubleLayers.Algebra` (73), `Mathlib` (19), `T048 ForMathlib` (3), `T098 GaloisFields.Statements` (2), `T121 SolubleLayers.ClassicalTheorems` (1).
- *Imported by (edges):* `T016 SolubleLayers.LinearMethod` (136), `T162 SolubleLayers.TwistPolynomials` (22), `T334 SolubleLayers.Main` (9), `T289 SolubleLayers.BoundaryPoints` (7), `T011 AllFields.EveryField` (5), `T103 SolubleLayers.ZetaCocycles` (4).
- *Declaration reach:* 2,740 / 3,242 declarations reached from Exit EF (`256 / 273` modules).

**Results fed.** Core Galois-representation and Fitting-ideal main conjecture input to `T016` (`LinearMethod`) and `T334` (`SolubleLayers.Main`) $\to$ `T234` $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T121 `ArtinConjecture.SolubleLayers.ClassicalTheorems` (52 files, 32,260 lines, 3,340 declarations)

**What it builds.** Proves from Mathlib foundations the classical local and global Galois cohomology, Brauer-group / Hasse norm theorem, global Artin reciprocity symbol, Chebotarev density, Tate local Euler–Poincaré characteristic formula, and anticyclotomic $\mathbb{Z}_p$-rank theorems (`Foundations` 28,951 lines, `LocalEulerCharacteristic` 1,810 lines, `PrincipalSeries` 698 lines, `ClassFieldTheory` 319 lines; namespace `ComplementsTheory` and `ArtinSoluble`).

**Main objects.**
- `ComplementsTheory.IdelicClassFields.IsOpenKernelHeckeCharacter` and local invariant/Artin symbol maps `s U v χ a` (`ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ArtinSymbol:184–278`): open-kernel idele characters $\omega : \mathbb{I}_k \to T$ and local cyclic Brauer/Artin invariant pairings at places $v$ of number fields. *Comparison:* standard idelic class field theory built over `GQ := Gal(ℚ̄/ℚ)` open subgroups $U$.

**Main theorems.**
- `hasse`, `sum`, `ev_prod`, and `frob` (`ArtinConjecture.SolubleLayers.ClassicalTheorems.Foundations.ArtinSymbol:184, 221, 238, 278`): proves the Hasse cyclic norm theorem (vanishing of all local invariants `s U v χ a = 0` implies global norm), the global Brauer reciprocity sum law $\sum_i s_U(v_i, \chi, a) = 0$, the product formula $\prod_{w \in S} \omega_w(u) = \omega((1, u))$ for principal ideles $u \in k^\times$, and the Frobenius evaluation at unramified places.
- Local Euler–Poincaré characteristic and anticyclotomic $\mathbb{Z}_p$-rank theorems (`LocalEulerCharacteristic.Main`, `AnticyclotomicAliases:5, 6`).

**Links.**
- *Imports out (edges):* `T146 SolubleLayers.SelmerGroups` (20), `Mathlib` (4), `T048 ForMathlib` (4), `T221 SolubleLayers.Algebra` (4), `T132`, `T097`, `T043`, `T098` (1 each).
- *Imported by (edges):* `T146 SolubleLayers.SelmerGroups` (12), `T133 GaloisFields.ClassFieldTheory` (7), `T016 SolubleLayers.LinearMethod` (7), `T011 AllFields.EveryField` (4), `T070 SolubleLayers.CharacterMainConjecture` (4), `T216 GaloisFields.GaloisCohomology` (2).
- *Declaration reach:* 3,289 / 3,340 declarations reached from Exit EF (`52 / 52` modules).

**Results fed.** Supplies classical class field theory, Tate local Euler characteristics, and Chebotarev density across `GaloisFields`, `SolubleLayers`, and `AllFields` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T146 `ArtinConjecture.SolubleLayers.SelmerGroups` (151 files, 23,937 lines, 2,804 declarations)

**What it builds.** Develops continuous profinite cochains, local Tate duality, Poitou–Tate / Greenberg–Wiles global duality (`PoitouTate` 4,128 lines, `GlobalDuality` 873 lines, `Duality` 1,354 lines), Brauer 2-cocycles (`Brauer` 1,285 lines), Kurihara Kolyvagin-type systems (`Kurihara` 1,203 lines), Green/Selmer determinants (`Lines` 1,174 lines), and nonvanishing/general-position theorems for Iwasawa Selmer determinants via Chebotarev auxiliary primes (`Chebotarev` 1,256 lines, `AuxiliaryPrimes` 706 lines, `GeneralPosition` 446 lines, `SelmerBundles` 352 lines).

**Main objects.**
- `ArtinSoluble.Tate.IsTate` (`ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingLocalDuality:48`) and `ρ.selmerDetGenerator` / `ρ.green` (`...Lines.GreenDeterminant:48`): `IsTate A r r'` is the symmetric Kummer-dual relation $r' \cong \mathrm{Hom}(r, A(1))$ on matrix representations over a local $p$-adic ring $A$; `selmerDetGenerator` and `green` are the determinant generator of a presented Selmer complex and the associated Green's matrix of local evaluations at marked auxiliary primes $Q$. *Comparison:* Greenberg–Wiles dual Selmer pairing paired with Kurihara's determinant/Green-function calculus for Selmer complexes.

**Main theorems.**
- `ArtinSoluble.PoitouTate₃.GreenbergWiles₃.Glob.arith` (`ArtinConjecture.SolubleLayers.SelmerGroups.GlobalDuality.Main:18`): verifies the arithmetic Poitou–Tate / Greenberg–Wiles duality axioms `Arith p` on open subgroups $U \le G_{\mathbb{Q}}$ filtered by inertia outside a finite set of places $v$.
- `ArtinSoluble.exists_not_isNilpotent_Xi` and `exists_general_position` (`...SelmerGroups.SelmerBundles.Nonvanishing:10`, `...GeneralPosition:13`): for $p \neq 2$ and $K \le E.E$, produces non-nilpotent Iwasawa Selmer $\Xi$-elements under nontrivial $\mathbb{Z}_p$-rank hypotheses and chooses deep auxiliary cosets placing finite families of rank-one lined representations simultaneously in general position.

**Links.**
- *Imports out (edges):* `T221 SolubleLayers.Algebra` (38), `T121 SolubleLayers.ClassicalTheorems` (12), `Mathlib` (8), `T132`, `T103`, `T048` (1 each).
- *Imported by (edges):* `T117 SolubleLayers.FittingIdeals` (89), `T016 SolubleLayers.LinearMethod` (71), `T011 AllFields.EveryField` (66), `T070 SolubleLayers.CharacterMainConjecture` (38), `T052 AllFieldsProofs.EveryField` (32), `T193 AllFields.GaloisPoints` (31), `T096 AllFields.EisensteinDivisor` (19).
- *Declaration reach:* 2,628 / 2,804 declarations reached from Exit EF (`149 / 151` modules).

**Results fed.** Heavy Selmer-duality hub feeding `T117`, `T070`, `T016`, `T193`, `T096`, and `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T162 `ArtinConjecture.SolubleLayers.TwistPolynomials` (129 files, 20,468 lines, 2,116 declarations)

**What it builds.** Constructs canonical skew-pair matrices and principal-minor "twist polynomials" (`polys G`) attached to characters $\chi$ and finite sets $Q$ of auxiliary probes across abelian and soluble layers (`CanonicalMatrices` 2,814 lines, `LayerInduction` 2,205 lines, `GroundField` 2,110 lines, `Dominance` 1,217 lines, `Descent` 1,155 lines, `RankBound` 1,002 lines, `Gauge` 875 lines, `RecognisingDeterminants` 780 lines, `AlternatingCycles` 770 lines, `CyclotomicDerivative` 709 lines), proving that for dominant generic twists $\chi$ in `big C` the principal minors uniquely determine the underlying gauge-equivalence class of canonical kernel matrices and descend rationally along layer steps.

**Main objects.**
- `ArtinSoluble.G.polys` (`ArtinConjecture.SolubleLayers.TwistPolynomials.Defs:55`) and `Can.BundledLayer.BasePair` (`...CanonicalMatrices.Main:12`): for a matrix pair $G : \mathrm{Bool} \to \mathrm{Matrix}(\iota,\iota,R)$, `polys G (t, J)` is the principal minor `pminor (G t) J` on $J \subseteq \iota$; `BasePair χ g` requires $g$ to be a skew pair of rank $\mathrm{rk}(D, D.K)$ whose principal minors equal the ground twist polynomial `groundTwistPolynomial C χ Q t`. *Comparison:* Richardson/procession/Loewy principal-minor invariants (after Bellaïche–Chenevier / Kurihara determinant recognition) reconstructing matrix representations up to diagonal/skew gauge from all principal minors.

**Main theorems.**
- `ArtinSoluble.G.Can.BundledLayer.eventually_base` (`ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Main:37`) and `eventually_solves` (`...CanonicalMatrices.DominantTwists:73`): when $L$ splits on $Q$ and $|Q| \ge \mathrm{enough}(\mathrm{rk}(D, D.K))$, for eventually all twists $\chi$ in `big C` a `BasePair χ g` exists and uniquely determines any matrix pair $g'$ of difference rank $\le \mathrm{rk}(D, D.K)$ sharing the same principal minors `polys`; across any finite set $\mathcal{C}$ of layer cases $(L, Q)$, for eventually all $\chi$ in `big C` there exists a global kernel datum $G : \mathrm{Ker}\,D\,C.\Omega$ solving every $(L, Q) \in \mathcal{C}$ rationally over `coefField C χ`.

**Links.**
- *Imports out (edges):* `T117 SolubleLayers.FittingIdeals` (22), `T146 SolubleLayers.SelmerGroups` (12), `T048 ForMathlib` (11), `T221 SolubleLayers.Algebra` (8), `T385`, `T492`, `T070`, `Mathlib` (1 each).
- *Imported by (edges):* `T016 SolubleLayers.LinearMethod` (51), `T011`, `T103` (2 each), `T096`, `T087`, `T052` (1 each).
- *Declaration reach:* 2,014 / 2,116 declarations reached from Exit EF (`129 / 129` modules).

**Results fed.** Supplies twist-polynomial determinant recognition and layer induction to `T016` (`LinearMethod`) $\to$ `T234` $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T221 `ArtinConjecture.SolubleLayers.Algebra` (88 files, 13,559 lines, 1,533 declarations)

**What it builds.** Foundational commutative, homological, and Iwasawa algebra shared across `SolubleLayers`, `AllFields`, and `GaloisFields.Families`: defines completed group algebras `ArtinSoluble.Iwasawa A G`, $p$-complete and complete Noetherian local rings (`PComplete`, `CA.IsCNL`), big Cohen–Macaulay modules (`CA.IsBigCM`), Plücker charts, Tate algebras, Čech/cochain complexes (`ArtinSoluble.Cx`), and the algebraic Jacquet lemma (`IwasawaAlgebra` 1,799 lines, `Presentations` 1,413 lines, `PluckerCharts` 1,218 lines, `Measures` 940 lines, `CompleteLocalRings` 934 lines, `CommutativeAlgebra` 862 lines, `Cech` 860 lines, `CohenMacaulay` 838 lines, `Normality` 799 lines, `Determinants` 748 lines, `JacquetLemma` 717 lines, `Density` 628 lines, `TateAlgebras` 501 lines).

**Main objects.**
- `ArtinSoluble.IsFiniteZpModule` and `ArtinSoluble.Iwasawa` (`ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra:4, 42`): `IsFiniteZpModule p G` characterizes a topologically finitely generated compact totally disconnected abelian pro-$p$ group $G$; `Iwasawa A G` is the projective-limit $A$-subalgebra
  $$\Lambda_A(G) := \varprojlim_{U \le_{\mathrm{open}} G} A[G/U] \;\subseteq\; \prod_{U \le_{\mathrm{open}} G} A[G/U].$$
  *Comparison:* exact classical completed group ring $A[[G]]$ of an abelian profinite group $G$ over a commutative ring $A$.

**Main theorems.**
- `ArtinSoluble.exists_deformation` and `exists_form_of_free` (`ArtinConjecture.SolubleLayers.Algebra.Measures.ExpansionFree:18, 57`): expands Iwasawa algebra elements along $\mathbb{Z}_p$-free generator families $g : \sigma \to G$ into multivariate formal power series $B[[X_i : i \in \sigma]]$ sending $[g_i] \mapsto f([g_i])(1 + b_i)$, and solves recursive augmentation-ideal Euler-factor systems $t(I) \equiv H_i([\varphi_i]) t(I \cup \{i\}) \pmod{(\tau_j - 1)_{j \in I \cup \{i\}}}$.
- `JacquetLemma.Main` (`...Algebra.JacquetLemma.Main`): finite-slope / ordinary Jacquet-module finite-generation and exactness lemmas over local coefficient rings.

**Links.**
- *Imports out (edges):* `Mathlib` (35), `T048 ForMathlib` (7), `T146 SolubleLayers.SelmerGroups` (2), `T117 SolubleLayers.FittingIdeals` (1).
- *Imported by (edges):* `T016 SolubleLayers.LinearMethod` (85), `T022 GaloisFields.Families` (78), `T117 SolubleLayers.FittingIdeals` (73), `T011 AllFields.EveryField` (71), `T146 SolubleLayers.SelmerGroups` (38), `T070 SolubleLayers.CharacterMainConjecture` (23), `T096 AllFields.EisensteinDivisor` (21), `T322 AllFields.RigidSpaces` (18), plus 20+ other topics (618 incoming external import edges).
- *Declaration reach:* 1,437 / 1,533 declarations reached from Exit EF (`88 / 88` modules).

**Results fed.** Universal Iwasawa-algebra and CNL-ring foundation across `SolubleLayers`, `GaloisFields`, and `AllFields` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T103 `ArtinConjecture.SolubleLayers.ZetaCocycles` (265 files, 40,922 lines, 4,530 declarations)

**What it builds.** Constructs $p$-adic Witt-valued adelic Sczech–Kronecker Eisenstein distributions and Katz/flipped zeta cocycles over CM fields (`KroneckerCocycle` 34,906 lines, top-level files 5,604 lines, `BoundaryPointsComparison` 412 lines), proves their Euler-factor removal, complex-conjugation functional-equation symmetry, and parity-sign vanishing (`KatzThetaProperties`), and includes a complete analytic-to-algebraic projective embedding / Chow theorem for polarized complex tori via theta functions (`KroneckerCocycle.PolarisedTorus.Chow.Part04`, Exit Chow).

**Main objects.**
- `ArtinSoluble.Z.K.AdelicDistribution`, `IsDist`, `KatzCocycle`, and `FlipCocycle` (`ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Statement:4, 6, 10, 20`): `AdelicDistribution k p n` is the space of $\mathbb{C}_p$-linear functionals on `((n → Af k) → ℂ_[p])`; `IsDist μ` requires operator norm $\le 1$ on compactly supported continuous functions (`bound`) and preservation of the Witt subring `Witt p` (`witt`); `KatzCocycle X` asserts for every finite configuration $G : \mathrm{Config}\,k\,n$ fitting the CM-type datum $X$ the existence of boundary-vanishing integral distributions $\mu(s)$ evaluating on box Schwartz tests to period multiples of the Kronecker–Sczech cochain `X.per e * X.kron H β v (...)`; `FlipCocycle` is its boundary-field variant across covers `Cover B f κ`. *Comparison:* $p$-adic interpolation of Sczech's $\mathrm{GL}_n$ Eisenstein–Kronecker cocycle generalizing Katz's two-variable $p$-adic Eisenstein measure on Hilbert/CM blumenthal-torus data, together with an explicit Lefschetz/Chow theta-embedding proof for complex tori $\mathbb{C}^g/\Lambda$ (`ThetaChow`).
- `ArtinSoluble.Z.KatzThetaProperties` (`...ZetaCocycles.Statement:6`): bundles `remove` (removal of Euler factors at $S_0 \setminus S$), `flip` (association of the Katz measure with its $c$-conjugate pushforward at $c$-stable deep levels), and `sign` (identically zero pushforward to any anticyclotomic group $G$ whenever $\mathrm{numComplexPlaces}(L, c) + j$ is odd, where $j$ counts inert deep primes in $S$). *Comparison:* $p$-adic functional equation and root-number $(-1)^{r_2/2 + j} = -1$ forced vanishing of anticyclotomic Katz $p$-adic $L$-functions.

**Main theorems.**
- `ArtinSoluble.Z.K.katzCocycle` and `flipCocycle` (`ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KroneckerClass:52, 68`): proves `KatzCocycle X` whenever $X.\mathrm{mixed} = \emptyset$ and proves `∃ cs, FlipCocycle T L cs` over boundary covers.
- `ArtinSoluble.ThetaChow.main` (`...KroneckerCocycle.PolarisedTorus.Chow.Part04:199`): for a lattice $\Lambda \subset \mathbb{C}^g$ (`IsLat Λ`) with a separating Siegel Riemann form $E$ (`Sieg Λ E`, `Sep Λ E`) whose weight-$w$ theta spaces `Th Λ E w` are basepoint-free and separate tangent covectors at $0$ for all $w > 0$, there exist $m \neq 0$ and a basis $\theta_0, \dots, \theta_{M-1} \in \mathrm{Th}(\Lambda, E, m)$ generating the graded ring $\bigoplus_{j \ge 0} \mathrm{Th}(\Lambda, E, jm)$ such that every common homogeneous polynomial zero $x \in \mathbb{C}^M$ of $(\theta_0, \dots, \theta_{M-1})$ lies on the affine cone $\{c \cdot (\theta_i(v))_i : v \in \mathbb{C}^g,\, c \in \mathbb{C}\}$ (projective normality and Zariski-closedness / Chow's theorem for the theta image of $\mathbb{C}^g/\Lambda$).

**Links.**
- *Imports out (edges):* `T070 SolubleLayers.CharacterMainConjecture` (43), `T048 ForMathlib` (19), `T222 SolubleLayers.PadicPeriods` (10), `T146 SolubleLayers.SelmerGroups` (8), `Mathlib` (8), `T289 SolubleLayers.BoundaryPoints` (6), `T016 SolubleLayers.LinearMethod` (5), `T117 SolubleLayers.FittingIdeals` (4).
- *Imported by (edges):* inside `ArtinConjecture`, `T016 SolubleLayers.LinearMethod` (101), `T130 AllFieldsProofs.LFunctions` (92), `T070 SolubleLayers.CharacterMainConjecture` (88), `T439 AllFieldsProofs.ClassFieldTheory` (43), `T087 SolubleLayers.AutomorphicForms` (33), `T081 AllFields.Complexes` (28), `T334 SolubleLayers.Main` (20); outside `ArtinConjecture`, `Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Chow` (1 edge — Exit Chow).
- *Declaration reach:* 4,369 / 4,530 declarations reached from Exit EF; 87 declarations reached from Exit Chow (`263 / 265` modules).

**Results fed.** Feeds Exit EF (23/29 upward trace; 18/26 import closure) via `T070`, `T016`, `T081`, and `T130`, and is also one of the folder's three direct external exits (Exit Chow, imported by `Motives.AbelianVarieties...Algebraisation.Chow`, which lies in the module import closure of `weights_zero_one_iff_abelian_varieties` and `section_conjecture_theorem`).

#### T334 `ArtinConjecture.SolubleLayers.Main` (52 files, 6,138 lines, 454 declarations)

**What it builds.** Defines the Stage 2 field class of soluble layers (`ArtinSoluble.Main.Wide.IsLayer`) and the Stage 2 main statement (`Main.Wide.Head`), proves closure of layers under solvable/cyclic extensions and subfields (`Main.Layers.GaloisTheory`, Exit Layers), and proves the conditional Stage 2 transfer and exactness engine (`Main.Wide.Nodes.head`, `Main.Wide.heads`) reducing `ArtinGalois.Head.Main ∧ Main.Wide.Head` to the partner data `Partner.A` and `Partner.B_linear` discharged in `T016`/`T234`.

**Main objects.**
- `ArtinSoluble.Main.Wide.IsLayer` and `Main.Wide.Head` (`ArtinConjecture.SolubleLayers.Main.Layers.Statement:4, 8`): `IsLayer F` holds for a field $F$ iff there exist a totally real number field $F_0$ and a number field $N$ with $F_0 \subseteq F \subseteq N$ (`IsScalarTower F₀ F N`), $N/F_0$ Galois, and $\mathrm{Gal}(N/F)$ solvable; `Main.Wide.Head` asserts that for all local Langlands data $(a,\varepsilon,\mathrm{rec})$ and every number field $F$ satisfying `IsLayer F`, `StrongArtin F rec (fun _ _ => True)` holds, and for every extension $K/F$ with `IsLayer K`, both `AutomorphicRepresentation.Induction` and `AutomorphicRepresentation.BaseChange` hold between $F$ and $K$. *Comparison:* widens Arthur–Clozel solvable base change from solvable extensions of totally real/CM fields to arbitrary subfields $F$ of Galois closures $N/F_0$ whose upper group $\mathrm{Gal}(N/F)$ is solvable (in particular covering every totally real field, every CM field, and every Galois extension of $\mathbb{Q}$).
- `ArtinSoluble.Main.FamilyTheorems`, `Main.Data`, and `Main.Wide.Nodes` (`...Main.Defs:22, 50`, `...Main.Layers.Main:3`): `FamilyTheorems` bundles the nine Stage 1 $p$-adic family theorems (`complexes`, `f0_join`, `f8_0`, `f8_1`, `f8_2a..c`, `f9_1`, `f9_2a` from `T022`); `Nodes` bundles the Stage 1 reciprocity, converse, rank, and transfer inputs (`a02`, `b03`, `conv`, `e22`, `e23`, `e52`, `sa`, `ib`) needed to run weak and exact base change/induction across layers. *Comparison:* modular interface decoupling the Galois-theoretic layer induction from the $p$-adic family construction.

**Main theorems.**
- `ArtinSoluble.Main.Wide.isLayer_iff`, `IsLayer.mid`, `IsLayer.of_galois`, and `IsLayer.exists_complex` (`ArtinConjecture.SolubleLayers.Main.Layers.GaloisTheory:8, 19, 38, 44`): identifies `IsLayer F` for an abstract number field $F$ with `ArtinGalois.Aut.Layer k` for an embedded subfield $k \subset \overline{\mathbb{Q}}$; proves closure under intermediate extensions $F \subseteq K \subseteq N$ with $N/F$ Galois solvable (`mid`), cyclic extensions (`LayerGaloisTheory.cyc`), and any Galois extension of a totally real field (`of_galois`); and shows every layer $F$ sits inside a totally complex $N$ Galois over a totally real $F_0$ with $\mathrm{Gal}(N/F)$ solvable.
- `ArtinSoluble.Main.Wide.Nodes.weakBC`, `Nodes.weakInd`, `Nodes.weak`, and `Nodes.head` (`...Main.Layers.Main:37, 43, 66, 73`): given `I : Nodes`, proves weak base change and weak induction between arbitrary layers $F \le K$, deduces temperedness above primes for Galois totally complex extensions of totally real fields (`temperedOfBoundedAbovePrime_holds`), and upgrades weak transfers to exact `Main.Wide.Head`.

**Links.**
- *Imports out (edges):* `T063 GaloisFields.GaloisRepresentations` (32), `T024 GaloisFields.AutomorphicForms` (24), `T103 SolubleLayers.ZetaCocycles` (20), `T023 GaloisFields.LFunctions` (18), `T098 GaloisFields.Statements` (16), `T117`, `T289`, `T070` (9 each).
- *Imported by (edges):* inside `ArtinConjecture`, `T016 SolubleLayers.LinearMethod` (50), `T022 GaloisFields.Families` (17), `T098 GaloisFields.Statements` (11), `T087 SolubleLayers.AutomorphicForms` (6), `T234 SolubleLayers.Complements` (4), `T011 AllFields.EveryField` (4); outside `ArtinConjecture`, `Functoriality.ClassesOfFields.{Main, Statement}` (2 edges — Exit Layers).
- *Declaration reach:* 395 / 454 declarations reached from Exit EF; 28 declarations reached from Exit Layers (`44 / 49` modules).

**Results fed.** Both an internal hub for Exit EF (`T234` and `T011` $\to$ 23/29 `Results` theorems) and the direct external target of Exit Layers (`Functoriality.ClassesOfFields.{Main, Statement}`, which proves `ArtinSoluble.H.layers` and feeds the same 23 `Results` theorems by upward declaration trace, 18/26 by import closure).

### 4.3 `ArtinConjecture.GaloisFields` (33 topics, 11,867 files, 1,160,495 lines)

`GaloisFields` carries out Stage 1 (namespaces `ArtinGalois` and `ArtinGaloisProofs`), establishing `ArtinGalois.Head.Main`: existence of the local Langlands correspondence (`LLC`), Artin's holomorphy conjecture for all continuous nontrivial irreducible Galois representations over all number fields (`ArtinAll`), Dedekind's zeta-quotient holomorphy conjecture for all extensions of number fields (`DedekindAll`), and strong Artin, automorphic induction, and base change for $\mathrm{GL}_n$ over number fields Galois over $\mathbb{Q}$. Its architecture separates interface statements (`T098 GaloisFields.Statements`, imported across 3,448 edges) and top-level wiring (`T290 GaloisFields.Assembly`) from 31 subject-specific proof packages: Hida/ordinary $p$-adic cohomological families (`T022`), analytic $L$-functions and converse/mean-value bounds (`T023`), cohomological and spectral automorphic forms (`T024`), a twisted/relative Jacquet–Ye style trace formula (`T059`), local–global Galois representations (`T063`), $p$-adic and real reductive group representation theory (`T078`, `T180`, `T101`, `T199`, `T320`), $p$-adic Hodge theory and cyclotomic tilt descent (`T119`), class field theory (`T133`), locally symmetric fan topology and Poincaré/de Rham duality (`T137`, `T152`, `T201`), commutative and homological algebra, adeles, Galois cohomology, harmonic analysis, number/local fields, measure theory, lattices, combinatorics, rigid polydiscs, valuations, heights, and Jordan's theorem on finite linear groups.

#### T098 `ArtinConjecture.GaloisFields.Statements` (987 files, 43,894 lines, 8,180 declarations)

**What it builds.** Central interface topic of Stage 1 (imported across 3,448 external edges), defining `ArtinGalois.Head.{ArtinAll, DedekindAll, M, Main}` (`MainTheorems.ArtinDedekind`) and the modular `Prop` contracts connecting the analytic/spectral side (`ConverseTheorem`, `SpectralDecomposition`, `MassFormula`, `LocalKernels`, `MeanValueTheory`, `RankinSelberg`, `LocalMeans`), the topological/cohomological side (`CohomologyComparison`, `CochainModel`, `CochainOperators`, `CohomologyModel`, `FundamentalClass`, `DeRhamDuality`, `RelativeHomology`, `HermitianSpaces`), and the $p$-adic family/Galois side (`Families`, `FamilyHypotheses`, `HidaSlices`, `GaloisFamilies`, `ZetaTower`, `ZetaCocycle`, `BaseChange`, `RamifiedPlaces`, `Rigidity`).

**Main objects.**
- `ArtinGalois.Head.ArtinAll`, `Head.DedekindAll`, and `Head.Main` (`ArtinConjecture.GaloisFields.Statements.MainTheorems.ArtinDedekind:3, 8, 15`):
  - `ArtinAll`: for every Galois extension $L/F$ of number fields, $N \in \mathbb{N}$, and continuous irreducible nontrivial $\rho : \mathrm{Gal}(L/F) \to \mathrm{GL}_N(\mathbb{C})$, there exists a $\mathbb{C}$-differentiable (entire) $\Lambda : \mathbb{C} \to \mathbb{C}$ satisfying `ArtinSatoTate.IsArtinLFunction ρ Λ`, i.e., $\Lambda(s) = \prod_{v \nmid \infty} \det\bigl(1 - (\mathrm{N}v)^{-s} \rho(\mathrm{Frob}_v)|_{V^{I_v}}\bigr)^{-1}$ for $\operatorname{Re} s > 1$ (uncompleted finite-place Euler product; equivalent to classical Artin holomorphy since archimedean $\Gamma$-factors never vanish);
  - `DedekindAll`: for every extension $K/F$ of number fields, there exists an entire $g : \mathbb{C} \to \mathbb{C}$ such that $\zeta_K(s) = g(s) \zeta_F(s)$ for all $\operatorname{Re} s > 1$;
  - `Head.Main`: `LLC ∧ ArtinAll ∧ DedekindAll`, plus for all local Langlands data $(a,\varepsilon,\mathrm{rec})$: `WellDefined rec`, `StrongArtin` over every number field $F$ Galois over $\mathbb{Q}$, and `Induction` and `BaseChange` between any number fields $F \subseteq K$ both Galois over $\mathbb{Q}$. *Comparison:* exact classical Artin holomorphy and Dedekind conjectures over *all* number fields already at Stage 1 (deduced from Galois closures over $\mathbb{Q}$ via Brauer induction and positivity/entireness), paired with strong Artin and functorial base change/induction restricted at Stage 1 to fields Galois over $\mathbb{Q}$.
- `ArtinGalois.Z.FiniteAdelicGeneralLinear₂`, `Z.Lev.val`, and `Z.Setup.cone` (`...Statements.ZetaTower.ZetaOperator:13, 164`, `...ZetaCocycle.AnalyticData:35`): finite-adelic $\mathrm{GL}_N(\mathbb{A}_K^\infty)$, graded endomorphism series attached to zeta-tower lifts, and the product cone of positive-definite Hermitian matrices across archimedean places of $K$. *Comparison:* locally symmetric space and $p$-adic zeta-operator data for $\mathrm{GL}_N$ over totally complex fields.

**Main theorems.** Interface topic consisting primarily of `Prop` and `structure` definitions (8,180 declarations) discharged across `T022`–`T546` and assembled in `T290`, `T334`, and `T234`.

**Links.**
- *Imports out (edges):* `T022 GaloisFields.Families` (118), `Mathlib` (94), `T024 GaloisFields.AutomorphicForms` (32), `T035 Functoriality.Statements` (26), `T104 Functoriality.SmallRank.Statements` (19), `T078 GaloisFields.PadicGroups` (14), `T023 GaloisFields.LFunctions` (12), `T334 SolubleLayers.Main` (11).
- *Imported by (edges):* 3,448 incoming edges across all `GaloisFields` topics (`T022` 726, `T024` 648, `T023` 382, `T063` 282, `T059` 149, `T101` 139, `T078` 120, `T290` 101, `T137` 90, ...), `SolubleLayers` (`T087` 162, `T016` 61, `T334` 16), and `AllFields` (`T011` Statement).
- *Declaration reach:* 5,624 / 8,180 declarations reached from Exit EF; 59 declarations reached from Exit Layers (`745 / 987` modules).

**Results fed.** Defines `ArtinGalois.Head.Main` and `Head.M`, imported directly into both `ArtinConjecture.SolubleLayers.Main.Layers.Statement` (Exit Layers) and `ArtinConjecture.AllFields.EveryField.Statement` (Exit EF) $\to$ 23/29 `Results` theorems by upward trace (18/26 by import closure).

#### T022 `ArtinConjecture.GaloisFields.Families` (1,972 files, 193,767 lines, 12,854 declarations)

**What it builds.** Constructs Hida-style ordinary and finite-slope $p$-adic cohomological families of automorphic forms and Galois representations on $\mathrm{GL}_N$ over totally complex extensions $K$ of totally real fields $F$ at odd primes $p = 2b+1 \ge 7$ (`Fam.Base`, `Fam.Datum`). Its subfolders build natural finite-rank matrix cochain complexes modeling twisted group cohomology at deep $p$-power levels (`FiniteModel` 2,891 lines, `NaturalModel` 2,542 lines, `LevelZeroModel` 1,814 lines, `LevelZeroPoints` 2,928 lines, `CohomologyFiniteness` 1,652 lines, `HomotopyActions` 2,252 lines), Hida level-control and fiber comparisons (`LevelComparison` 2,295 lines, `Nebentypus` 2,321 lines, `WeightEstimate` 3,527 lines, `SplitWeightSpace` 1,639 lines), family counts, trace comparisons, Eisenstein points, and base-change / soluble / cyclic descent along families (`FamilyCount` 2,855 lines, `GenericTrace` 2,385 lines, `ClassicalPointTrace` 2,139 lines, `GaloisAction` 2,129 lines, `FamilyBaseChange` 2,030 lines, `FamilyThroughPoint` 2,019 lines, `EigenspaceCount` 1,949 lines, `SolubleDescent` 1,937 lines, `EisensteinPoints` 1,901 lines, `FormBaseChange` 1,688 lines, `DescentComponent` 1,676 lines, `CyclicTwist` 1,672 lines, `BlockPolynomials` 1,661 lines, `ChangeOfDatum` 1,642 lines).

**Main objects.**
- `ArtinGalois.Par.Fam` (`ArtinConjecture.GaloisFields.Families.LocalParameters.GammaFactors:37`): global Langlands parameter family over a number field $F$ of rank $n$, packaging a rank-$n$ Weil–Deligne parameter `fin v : WD (lf v) n` at every finite place $v$ (unramified outside a finite set), real Weil parameters `re w` of dimension sum $n$ at real places, and $n$-element multisets `co w` of complex Weil characters at complex places. *Comparison:* global collection of local Langlands parameters at all places (the Stage 1 counterpart of `AutomorphicRepresentation.Fam F n`).
- `ArtinGalois.Fam.Base` and `Fam.Datum` (`...Families.Statements.Defs:19, 36`): `Base` fixes an odd prime $p = 2b+1 \ge 7$, weight spacing $\kappa \ge 2$, and field isomorphism $\overline{\mathbb{Q}}_p \simeq \mathbb{C}$; `Datum B` fixes a totally real subfield $F \subset \overline{\mathbb{Q}}$ and a number field $K \ge F \cdot B.E$ with $B.E \cap F = \mathbb{Q}$. *Comparison:* odd-prime CM/totally-complex Hida-family base datum where rank and prime satisfy $p = 2b+1$.
- `ArtinGalois.Fam.LevelZeroNaturalModelFinOrder` and `FibreMatchLargeLevel` (`...Statements.FamilyHypotheses.NaturalFiniteModelCases:92`, `...Families.HidaControl.NilpotenceLargeLevel:9`): assert that for any standing datum $D$, basic weight $W_0$, and finite-order arithmetic specialization $f_0$ of the level-weight-diamond Iwasawa algebra, at all deep $p$-levels $c' \ge c_0$ there exists a bounded complex of finite free `f0.range`-matrices `(rkZ, dZ)` carrying chain-homotopy-commuting matrix representatives `(uZ, nZ, tZ)` of invertible ($U_p$), nilpotent, and spherical Hecke operators that maps quasi-isomorphically to the mod-$I_m$ level cochain complexes for every $m$ and recovers `TwistedCohomologyAtPoint` over $\overline{\mathbb{Q}}_p$ (`FibreMatchLargeLevel` matches base-changed matrix complexes with `LevelCochainComplex₃` at arbitrary Nebentypus quotients $R$). *Comparison:* K. Fujiwara / Taylor–Wiles / Hansen–Thorne style perfect finite-matrix chain-complex control theorem for ordinary/finite-slope $\mathrm{GL}_N$ group cohomology over multi-variable weight-diamond rings.

**Main theorems.**
- `ArtinGalois.Fam.fMMod0cF_holds` (`ArtinConjecture.GaloisFields.Families.LevelZeroModel.Main:10`) and `ArtinGalois.Fam.fibreMatchLargeLevel_holds` (`...FibreComparison.Main02:10`): unconditionally prove `LevelZeroNaturalModelFinOrder` and `FibreMatchLargeLevel`.
- `ArtinGalois.ReciprocityTheoremAssembly.n_K_l5_holds` (`...Families.CyclicDescent.Main:28`): proves the cyclic family-descent theorem `N_K_l5` (`∀ [Fam.CanP], K_l5`) from étale locus control and descent.

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (726), `Mathlib` (231), `T024 GaloisFields.AutomorphicForms` (215), `T101 GaloisFields.HeckeAlgebras` (142), `T221 SolubleLayers.Algebra` (78), `T274 GaloisFields.LocalFields` (72), `T063 GaloisFields.GaloisRepresentations` (72), `T048 ForMathlib` (51).
- *Imported by (edges):* `T016 SolubleLayers.LinearMethod` (562), `T290 GaloisFields.Assembly` (182), `T098 GaloisFields.Statements` (118), `T101 GaloisFields.HeckeAlgebras` (82), `T087 SolubleLayers.AutomorphicForms` (78), `T063 GaloisFields.GaloisRepresentations` (54).
- *Declaration reach:* 11,206 / 12,854 declarations reached from Exit EF (`1,766 / 1,970` modules).

**Results fed.** Largest $p$-adic family engine of Stage 1 and primary input to `T016` (`LinearMethod`, 562 edges) and `T290` (`GaloisFields.Assembly`, 182 edges) $\to$ `T234` $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T024 `ArtinConjecture.GaloisFields.AutomorphicForms` (1,806 files, 184,308 lines, 12,983 declarations)

**What it builds.** Develops the analytic, cohomological, and base-change theory of cuspidal and isobaric automorphic forms on $\mathrm{GL}_N$ over Galois/CM field towers (`FieldTowers.Setting`, `Tower2`). Its subfolders cover weak induction and cyclic/toral base change (`WeakInduction` 3,940 lines, `CyclicDescent` 2,761 lines, `CyclicBaseChange` 2,209 lines, `ToralBaseChange` 1,803 lines, `VirtualRestriction` 1,743 lines), harmonic forms, Stokes's theorem on locally symmetric quotients, ray-form/theta integrals, and bottom-degree cohomology occurrence (`ShuffleProductCycle` 3,620 lines, `HarmonicCochains` 2,480 lines, `HarmonicForms` 2,280 lines, `StokesOnQuotient` 2,126 lines, `TotallyComplexCohomology` 1,942 lines, `ThetaConvergence` 1,914 lines, `ThetaSpectralDecomposition` 1,854 lines, `RayFormIntegral` 1,760 lines), and spectral kernels, Petersson/Whittaker Sobolev norms, Capelli spectral measures, and Galois signs on cohomology (`SystemExistence` 3,371 lines, `Slices` 3,350 lines, `HalfIntegralShift` 3,077 lines, `SpectralKernel` 2,451 lines, `PeterssonProduct` 2,326 lines, `CapelliSpectralMeasure` 2,255 lines, `SobolevWhittaker` 2,001 lines, `SliceSquareIntegrability` 1,973 lines, `SignLemma`).

**Main objects.**
- `ArtinGalois.FieldTowers.Setting` and `Tower2` (`ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs:91`, `...PrimeRankDefs:14`): `Setting k k' L K` packages a tower of subfields $k \le k' \le K \le L$ inside $\overline{\mathbb{Q}}$ finite-dimensional over $\mathbb{Q}$ such that $k'/k$ is finite abelian Galois, $L/k'$ is Galois, and $L/k$ is Galois; `Tower2 k` over a CM field $k$ packages a prime rank $N$ (`N.Prime`), regular weight gap $\ge 2$, and bound $N \le e_0$. *Comparison:* field-tower configuration used in both Stage 1 and Stage 3 (`HypAt` in `T011`) to twist cusp forms on $K$ by characters of an abelian extension $k'/k$ inside a common Galois closure $L/k$.
- `ArtinGalois.ConsequencesOfLocalLanglands.GaloisSignOfLocalLanglands` (`...Statements.CuspidalCohomology.Main:11`) and `RayForm.OmegaIntegralEqRayFormWedgeOfTheta` (`...Analysis.RayForm.Assembly:11`): `GaloisSignOfLocalLanglands` asserts that `LLC` and strong multiplicity one determine the complex-conjugation/Galois sign action on bottom-degree cuspidal cohomology `GaloisSignOnCohomology D`; `OmegaIntegralEqRayFormWedgeOfTheta` equates the quotient integral of $\Omega$ with the wedge pairing against the ray form constructed from theta decay via Stokes vanishing on the arithmetic quotient. *Comparison:* Clozel/Ash–Ginzburg archimedean sign and Kudla–Millson / Sczech theta-ray differential-form pairing on $\mathrm{GL}_N$ locally symmetric spaces.

**Main theorems.**
- `ArtinGalois.ConsequencesOfLocalLanglands.galoisSignOfLocalLanglands_holds` (`ArtinConjecture.GaloisFields.AutomorphicForms.SignLemma.Main:8`) and `ArtinGalois.RayForm.omegaIntegralEqRayFormWedgeOfTheta_holds` (`...RayFormIntegral.Main:5`): prove `GaloisSignOfLocalLanglands` and `OmegaIntegralEqRayFormWedgeOfTheta`.
- `occurrence_reduction_hypotheses`, `regAlgConjugateOver_of_core`, and `twistedCohomologyAllShifts_of_core` (`...CohomologyOccurrence.Reduction:45, 49, 53`): prove `RCt.A2o ∧ RCt.FrN` and deduce untwisted and all-shift twisted cuspidal cohomology occurrence over odd-rank totally complex fields from `Core2All`.

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (648), `T001 Functoriality.SmallRank.AutomorphicForms` (248), `Mathlib` (110), `T101 GaloisFields.HeckeAlgebras` (98), `T048 ForMathlib` (80), `T023 GaloisFields.LFunctions` (78), `T063 GaloisFields.GaloisRepresentations` (76), `T029 Reciprocity.RegularWeight.AutomorphicForms` (57).
- *Imported by (edges):* `T016 SolubleLayers.LinearMethod` (238), `T022 GaloisFields.Families` (215), `T087 SolubleLayers.AutomorphicForms` (150), `T290 GaloisFields.Assembly` (133), `T023 GaloisFields.LFunctions` (114), `T063 GaloisFields.GaloisRepresentations` (79), `T011 AllFields.EveryField` (14).
- *Declaration reach:* 9,890 / 12,983 declarations reached from Exit EF; 20 declarations reached from Exit Layers (`1,423 / 1,805` modules).

**Results fed.** Feeds both Exit EF (via `T022`, `T290`, `T087`, `T016`, and directly `FieldTowers.Setting` in `T011`) and Exit Layers (via `T334`) $\to$ 23/29 `Results` theorems by upward trace (18/26 by import closure).

#### T059 `ArtinConjecture.GaloisFields.TraceFormula` (884 files, 86,426 lines, 6,482 declarations)

**What it builds.** Develops a twisted/Hermitian relative trace formula (Jacquet–Ye / Flicker–Rallis style) for the $\sigma$-conjugacy action $s \mapsto x^{-1} s \bar{x}$ on $\mathrm{GL}_N(\mathbb{A}_k)$ over a CM field $k$ relative to its maximal real subfield $F$. Its subfolders analyze $\sigma$-conjugacy rank orbits, unipotent fibrations, column moves, and orbital factorization (`RankOrbits` 3,011 lines, `OrbitalFactorisation` 2,007 lines, `OrbitSum` 1,966 lines, `GeometricSide` 1,679 lines, `ColumnMove` 1,264 lines, `OrbitBoundedness` 1,195 lines, `UnipotentFibration` 1,179 lines, `ColumnMoveIntegrability` 1,172 lines), split and nonsplit/inert local orbital unfolding, regularity, and section changes (`LocalCancellation` 2,647 lines, `NonsplitLeftTranslation` 2,527 lines, `NonsplitSectionChange` 2,435 lines, `LevelReduction` 2,177 lines, `SplitUnfoldingPointwise` 1,731 lines, `NonsplitOrbitalConvergence` 1,678 lines, `NonsplitJointConvergence` 1,615 lines, `SplitUnfolding` 1,527 lines, `SplitOrbitalIntegral` 1,494 lines, `InertOrbitalIntegral` 1,267 lines), and the spectral cutoff, spectral measure, and weighted variation (`SpectralMeasure` 2,803 lines, `SpectralCutoff` 2,460 lines, `WeightedVariation` 2,319 lines, `SpectralLimit` 2,252 lines, `TrivialSlices` 2,096 lines, `SliceLevel` 2,005 lines).

**Main objects.**
- `ArtinGalois.SliceCentralCharacter.GlobalChoices` and `GlobalChoices.act` (`ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GeometricSide:18, 40`): fixes an adelic complex-conjugation involution $c : \mathbb{A}_k \simeq \mathbb{A}_k$ on a CM field $k$, a nontrivial additive character $\psi : \mathbb{A}_k/k \to S^1$ trivial on the real fixed adeles $c(x) = x$, a normalized Haar measure $\mu$ of covolume $1$, and the twisted conjugation action $\mathrm{act}(s, x) = x^{-1} s \bar{x}$ on $\mathrm{GL}_N(\mathbb{A}_k)$. *Comparison:* Flicker–Rallis / Jacquet–Ye relative trace formula setup comparing Whittaker-Kuznetsov periods on $\mathrm{GL}_N(\mathbb{A}_k)$ with Hermitian/asai periods over $k/k^+$.

**Main theorems.**
- `ArtinGalois.EllipticWhittakerLocal.stepLeftSideProductFormAllFields_holds` (`ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.Main:87`), `yLeftCol_holds` (`...NonsplitLeftTranslation.Main:5`), and `yReg_holds` (`...NonsplitOrbitalRegularity.Main:7`): prove the inductive product-measure factorization `StepLeftSideProductFormAllFields` of split orbital integrals (with explicit Jacobian $|\det g_1| |\det g_2| |2 d_v|^{e + (r+n-j)/2}$), left-column translation invariance `YLeftCol`, and regularity/scaling of inert translated orbital integrals `YReg` ($|c|_{x}^{1/2} \lambda^{j'} |\det b| \, I_{\mathrm{in}}$).

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (149), `T078 GaloisFields.PadicGroups` (63), `T048 ForMathlib` (61), `Mathlib` (55), `T024 GaloisFields.AutomorphicForms` (50), `T023 GaloisFields.LFunctions` (46), `T205 GaloisFields.Adeles` (26), `T116 Functoriality.SmallRank.Adeles` (10).
- *Imported by (edges):* `T087 SolubleLayers.AutomorphicForms` (55), `T023 GaloisFields.LFunctions` (39), `T016 SolubleLayers.LinearMethod` (20), `T078 GaloisFields.PadicGroups` (17), `T024 GaloisFields.AutomorphicForms` (13), `T098 GaloisFields.Statements` (5).
- *Declaration reach:* 5,003 / 6,482 declarations reached from Exit EF (`714 / 884` modules).

**Results fed.** Supplies the relative-trace-formula spectral mass and orbital unfolding identities to `T023`, `T024`, `T087`, and `T016` $\to$ `T234`/`T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T063 `ArtinConjecture.GaloisFields.GaloisRepresentations` (784 files, 80,309 lines, 5,491 declarations)

**What it builds.** Develops local–global compatibility, Weil–Deligne parameter operations, Mackey/monomial/dihedral induction, conductor bounds under restriction, adapted integral lattices, and tower automorphy-lifting setup for Galois representations over number fields (`WeilDeligne` 3,828 lines, `LocalGlobalCompatibility` 3,261 lines, `AdaptedIntegralModel` 2,934 lines, `RootRatios` 2,284 lines, `BoundedParameters` 2,244 lines, `ConjugateDual` 1,903 lines, `CyclicExtension` 1,860 lines, `InertiaMultiplicity` 1,793 lines, `InducedRepresentation` 1,622 lines, `LiftsInTowers` 1,577 lines, `OperationsPreservation` 1,492 lines, `DihedralInduction` 1,469 lines, `PolarisedLifts` 1,418 lines, `Reflections` 1,417 lines, `LiftExistence` 1,409 lines, `MackeyFormula` 1,286 lines, `ArtinMonomial` 1,282 lines).

**Main objects.**
- `ArtinGalois.ReciprocityTheoremAssembly.H_Five` (`ArtinConjecture.GaloisFields.Assembly.Reciprocity.Statement:6`) and `RestrictionConductorUpper.CondResUpL` (`...Statements.RamifiedPlaces.ConductorRestrictionUpper:6`): `H_Five` is the implication from family/Selmer inputs (`FIn`, `SIn`) and special-prime twisted-trace hypotheses (`FA.TwistedTraceHypothesesSpecialPrime`, `TwistedTraceLemmaSpecialPrime`) to the five-clause Galois-family reciprocity package `TopFive`; `CondResUpL` asserts that `LLC` and Weil–Deligne conductor formalism imply the upper bound `TopFieldSupport.CondResUp` on conductors of restricted monodromy-free ($N=0$) Weil–Deligne representations along finite local extensions $x \to y$ of degree $e_i f_i$. *Comparison:* Artin-conductor restriction inequality $f(\mathrm{Res}_{K_w/F_v} V) \le e(w/v) f(V)$ and Galois reciprocity assembly for $p$-adic families.

**Main theorems.**
- `ArtinGalois.ReciprocityTheoremAssembly.h_Five_holds` (`ArtinConjecture.GaloisFields.GaloisRepresentations.FamilyReciprocity.FamilyHypothesis:23`), `z_pre2_holds : LargeFieldChoiceOfConjugation` (`...LiftsInTowers.Main:5`), and `ArtinGalois.RestrictionConductorUpper.condResUpL_holds` (`...ConductorRestriction.UpperBound:92`): prove `H_Five`, global complex-conjugation field selection for tower lifts, and `CondResUpL`.
- `ArtinGaloisProofs.ArchimedeanGammaOrders.det` (`...SmallParameters.ArchimedeanPlaces:8`): multiset uniqueness lemma used to pin down archimedean $\Gamma$-shift parameters from pole-order comparisons ($L$-function $\Gamma$-factor matching).

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (282), `T024 GaloisFields.AutomorphicForms` (79), `T022 GaloisFields.Families` (54), `Mathlib` (47), `T274 GaloisFields.LocalFields` (37), `T023 GaloisFields.LFunctions` (36), `T007 Functoriality.SmallRank.GaloisRepresentations` (31), `T035 Functoriality.Statements` (25).
- *Imported by (edges):* `T290 GaloisFields.Assembly` (110), `T023 GaloisFields.LFunctions` (108), `T024 GaloisFields.AutomorphicForms` (76), `T022 GaloisFields.Families` (72), `T087 SolubleLayers.AutomorphicForms` (68), `T016 SolubleLayers.LinearMethod` (41), `T334 SolubleLayers.Main` (32).
- *Declaration reach:* 4,412 / 5,491 declarations reached from Exit EF (`627 / 784` modules).

**Results fed.** Core Galois/Weil–Deligne hub for `T290`, `T022`, `T023`, `T024`, `T334`, and `T016` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T078 `ArtinConjecture.GaloisFields.PadicGroups` (581 files, 64,321 lines, 4,899 declarations)

**What it builds.** Local representation theory and harmonic analysis on $\mathrm{GL}_n(F)$ over non-archimedean local fields $F$: compact induction, Kirillov and Whittaker models, Bernstein–Zelevinsky mirabolic pairings, formal degrees and Schur orthogonality, parahoric/Borel Jacquet modules, Casselman–Shalika/Shintani unramified formulas, and split/inert local relative-trace-formula test functions and periods (`CompactInduction` 4,252 lines, `WhittakerPeriods` 2,583 lines, `ShuffleCount` 2,422 lines, `BorelCoinvariants` 2,405 lines, `OrbitalIntegralUnfolding` 2,403 lines, `WhittakerInversion` 2,267 lines, `LocalTrace` 2,249 lines, `PrincipalSeries` 2,234 lines, `KirillovModel` 2,196 lines, `WhittakerSupport` 2,075 lines, `SplitPlaceTestFunctions` 1,948 lines, `SchurOrthogonality` 1,729 lines, `FormalDegree` 1,720 lines, `JacquetEigenspace` 918 lines, `ShintaniFormula` 895 lines).

**Main objects.**
- `ArtinGalois.AutomorphicHeckeAnalysis.WhittakerSchurOrthogonality.BernsteinZelevinskyPairingUnique` (`ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.Main:15`, `...Statements.MassFormula.SpectralMass`): asserts that for dual supercuspidal representations $\sigma_1, \sigma_2$ of $\mathrm{GL}_{m+1}(F)$ with unitary central character and nonzero Whittaker functionals $\Lambda_1$ (for $\psi$) and $\Lambda_2$ (for $\psi^{-1}$), every bilinear pairing $B : \sigma_1 \times \sigma_2 \to \mathbb{C}$ invariant under the mirabolic subgroup $P_{m+1} = \{p \in \mathrm{GL}_{m+1}(F) : e_{m+1} p = e_{m+1}\}$ is a scalar multiple $c \cdot Q.\mathrm{per}(W_a, W_b)$ of the Kirillov–Whittaker integral pairing. *Comparison:* Bernstein's $P$-invariant pairing uniqueness theorem on irreducible generic/supercuspidal representations of $\mathrm{GL}_n(F)$.
- `ArtinGalois.EllipticWhittakerLocal.Fam` (`...PadicGroups.LocalIdentity.InertSlices:80`): probability-space spectral packet $(\Omega, \mu, \tau_\omega, W_\omega)$ of local representations of $\mathrm{GL}_{m+1}(F)$ whose local Langlands parameters are tempered. *Comparison:* tempered Plancherel local Whittaker packet for inert quadratic extensions.

**Main theorems.**
- `xPUniq_holds : BernsteinZelevinskyPairingUnique` and `SpectralMassPieces.xSchur_holds : XSchur` (`ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.Main:15, 57`): prove mirabolic pairing uniqueness and the Whittaker–Schur orthogonality identity $\int_{G/Z} f_{W_1,W_2}(s)\,\overline{f_{u_1,u_2}(s)}\,ds = b \cdot \langle W_1, u_1 \rangle_{\mathrm{Kir}} \langle W_2, u_2 \rangle_{\mathrm{Kir}}$ ($b > 0$) feeding the spectral mass asymptotics $T^{-(N(N-1)/4)}$.
- `ArtinGalois.PrincipalSeriesJacquet.l4Done_holds` (`...PadicGroups.JacquetEigenspace.Main:20`): proves the parahoric Jacquet-module eigenspace decomposition `ParahoricJacquetModule.L4`.

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (120), `T038 Functoriality.SmallRank.PadicGroups` (54), `T116 Functoriality.SmallRank.Adeles` (35), `T023 GaloisFields.LFunctions` (30), `Mathlib` (27), `T001`, `T048`, `T135` (24 each).
- *Imported by (edges):* `T023 GaloisFields.LFunctions` (124), `T087 SolubleLayers.AutomorphicForms` (84), `T059 GaloisFields.TraceFormula` (63), `T024 GaloisFields.AutomorphicForms` (30), `T016 SolubleLayers.LinearMethod` (22), `T101 GaloisFields.HeckeAlgebras` (21).
- *Declaration reach:* 3,474 / 4,899 declarations reached from Exit EF (`411 / 581` modules).

**Results fed.** Local $p$-adic Whittaker/Jacquet/Plancherel foundation for `T059`, `T023`, `T101`, `T087`, and `T016` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T101 `ArtinConjecture.GaloisFields.HeckeAlgebras` (387 files, 42,340 lines, 3,194 declarations)

**What it builds.** Develops global and local Hecke algebras, Satake and Bernstein idempotents, Flath tensor-product decomposition, parahoric eigenlines, Hida ordinary projectors, and the spectral functional calculus on $L^2$ automorphic spaces (`SpectralMeasure` 3,130 lines, `OrdinaryPart` 2,481 lines, `ParahoricEigenline` 2,137 lines, `TraceCommutation` 1,706 lines, `MonomialRestriction` 1,602 lines, `LocalOperators` 1,520 lines, `SpectralSupport` 1,431 lines, `LocalHeckeTrace` 1,405 lines, `FunctionalCalculus` 1,337 lines, `AbstractCount` 1,332 lines, `SphericalCommutativity` 1,138 lines, `MiddleDegreeIrreducibility` 1,026 lines, `BlockIdempotents` 990 lines, `SatakeIsomorphism` 757 lines, `BernsteinTypes` 704 lines, `FlathDecomposition` 565 lines).

**Main objects.**
- `ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus.HeckeCalculusInput` (`ArtinConjecture.GaloisFields.Statements.ConverseTheorem.HeckeCalculus:45`) and `SpectralMeasureComparison.XBr` (`...Statements.SpectralDecomposition.SpectralMeasureComparison:9`): `HeckeCalculusInput` asserts that whenever the joint unramified Hecke spectral functional calculus $\Phi$ applied to an $L^2$ vector $w$ has $\sum_i \Phi(m_i) R(\beta_i) \Phi(\mathbf{1}_{F \neq 0}) w \neq 0$, there exist a Satake parameter point $x$ with $F(x) \neq 0$ and a nonzero smooth moderate-growth Hecke eigenfunction $f$ at $x$ that is an eigenfunction of $\sum_j \overline{m_j(x)} R(\beta_j^*) \sum_i m_i(x) R(\beta_i)$ with nonzero eigenvalue $\tau$; `XBr` equates the mixed Poincaré–Petersson spectral measure and the Whittaker spectral measure on the Poincaré closure. *Comparison:* joint $C^*$/von Neumann spectral disintegration of commuting spherical Hecke operators producing genuine smooth moderate-growth automorphic eigenfunctions from positive spectral mass.

**Main theorems.**
- `xCalc_holds : HeckeCalculusInput`, `xCalc2_holds`, and `xInv_holds : SphericalClosureInvarianceClaim` (`ArtinConjecture.GaloisFields.HeckeAlgebras.FunctionalCalculus.MainKey:4, 6, 8`): prove the joint Hecke functional calculus eigenfunction extraction and invariance of the spherical $L^2$-closure.
- `SpectralMeasureComparison.xBr_holds : XBr` (`...HeckeWords.Assembly:9`): proves equality of mixed Poincaré and Whittaker spectral integrals against bounded measurable functions on Satake parameter space `Dat k`.

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (139), `T022 GaloisFields.Families` (82), `T024 GaloisFields.AutomorphicForms` (43), `Mathlib` (34), `T001 Functoriality.SmallRank.AutomorphicForms` (30), `T078 GaloisFields.PadicGroups` (21), `T048 ForMathlib` (17), `T038` (10).
- *Imported by (edges):* `T022 GaloisFields.Families` (142), `T024 GaloisFields.AutomorphicForms` (98), `T016 SolubleLayers.LinearMethod` (73), `T087 SolubleLayers.AutomorphicForms` (32), `T078 GaloisFields.PadicGroups` (23), `T023 GaloisFields.LFunctions` (15).
- *Declaration reach:* 2,506 / 3,194 declarations reached from Exit EF (`308 / 387` modules).

**Results fed.** Supplies both ordinary Hida-projector algebra (`T022`, `T016`) and $L^2$ Hecke spectral disintegration (`T024`, `T023`) $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T119 `ArtinConjecture.GaloisFields.PadicHodgeTheory` (364 files, 32,810 lines, 2,879 declarations)

**What it builds.** Proves Ax–Sen–Tate / Tate–Sen decompletion along the cyclotomic tower and its perfection/tilt, Frobenius-annulus power-series divisibility, $B_{\mathrm{dR}}^+$-level maps, Kisin crystalline ring bounds, and de Rham / crystalline recognition for $p$-adic families (`CyclotomicDescent` 1,958 lines, `CyclotomicTilt` 1,867 lines, `CrystallineExtensions` 1,674 lines, `AnnulusLevelMaps` 1,180 lines, `CrystallineBound` 1,153 lines, `FrobeniusAnnulus` 1,122 lines, `CompletionSplitting` 1,051 lines, `InertiaCoinvariants` 1,012 lines, `CrystallineConnection` 927 lines, `ModPIsomorphism` 912 lines, `CircleDescent` 896 lines, `Breaks` 883 lines, `TateSen` 813 lines, `CrystallineSlopes` 812 lines, `DeRhamInvariants` 780 lines, `KisinCrystallineRing` 762 lines, `DeRhamFamilies` 745 lines, `AxSenTateTilt` 628 lines).

**Main objects.**
- `ArtinGalois.DeRhamFamilies.Setting` (`ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.Defs:190`): for a finite local $\mathbb{Q}_p$-algebra $(A, r : A \to \mathbb{Q}_p)$ at a prime $p \ge 7$ with residue degree $f \ge 3$, packages a matrix representation $\rho : \Gamma_p \to \mathrm{Matrix}(\mathrm{Fin}\,N, \mathrm{Fin}\,N, A)$ lifting $D.\mathrm{mat}$ along $r$ together with a separating set $\mathcal{Y}$ of crystalline/de Rham test specializations (`Enough r 𝒴`). *Comparison:* Berger–Colmez / Kisin overconvergent family de Rham / crystalline specialization setting over Artinian local $\mathbb{Q}_p$-algebras.
- `ArtinGalois.CyclotomicTiltDescent.Step178` (`...PadicHodgeTheory.FrobeniusAnnulus.Iteration:38`) and `PadicHodgeTateDualityStatements.Lvl178C` (`...FrobeniusAnnulus.LevelMaps:64`): `Step178` propagates $(\gamma - 1)$-inversion and $\varpi^k$-divisibility bounds on Laurent series over the tilted field `Fl q` across $q^m$-layers of the cyclotomic circle action; `Lvl178C` asserts coherent $B_{\mathrm{dR}}^+$-annulus level maps for every prime $q$. *Comparison:* Colmez–Cherbonnier / Berger $(\varphi,\Gamma)$-module overconvergence and Tate–Sen descent estimates on the Frobenius annulus.

**Main theorems.**
- `ArtinGalois.CyclotomicTiltDescent.step178_holds` (`ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.InductiveStep:5`), `iter178b_holds` (`...SeriesDivisibility.Iteration:4`), and `PadicHodgeTateDualityStatements.lvl178C_holds` (`...AnnulusLevelMaps.Main:4`): prove `Step178`, `Iter178b`, and `Lvl178C`.

**Links.**
- *Imports out (edges):* `T054 Functoriality.SmallRank.PadicHodgeTheory` (68), `T098 GaloisFields.Statements` (41), `T027 Reciprocity.RegularWeight.PadicHodgeTheory` (35), `Mathlib` (31), `T015 Reciprocity.RegularWeight.GaloisRepresentations` (14), `T222 SolubleLayers.PadicPeriods` (14), `T007` (9), `T022` (7).
- *Imported by (edges):* `T087 SolubleLayers.AutomorphicForms` (36), `T290 GaloisFields.Assembly` (16), `T170 AllFieldsProofs.AdelicLevels` (15), `T016 SolubleLayers.LinearMethod` (14), `T063 GaloisFields.GaloisRepresentations` (14), `T109 AllFieldsProofs.CrystallineLifting` (8).
- *Declaration reach:* 2,123 / 2,879 declarations reached from Exit EF (`304 / 364` modules).

**Results fed.** Supplies Tate–Sen / cyclotomic-tilt $p$-adic Hodge descent to `T290`, `T087`, `T016`, `T170`, and `T109` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T133 `ArtinConjecture.GaloisFields.ClassFieldTheory` (306 files, 27,609 lines, 1,929 declarations)

**What it builds.** Constructs algebraic Hecke characters and their $p$-adic Galois avatars, Grunwald–Wang characters with prescribed local behaviors, dihedral and rank-two quadratic monomial lifts, Kummer extensions, and Frobenius conjugation separation across $p$-dimensional axis families (`GrunwaldWang` 2,358 lines, `NormCharacter` 1,637 lines, `HeckeCharacters` 1,617 lines, `DihedralCocycle` 1,539 lines, `PadicHomomorphism` 1,524 lines, `ConjugateFrobenius` 1,290 lines, `KummerExtensions` 1,175 lines, `AxisArtinMap` 1,111 lines, `AuxiliaryCharacters` 1,085 lines, `RayClassCharacters` 1,055 lines, `RankOneReciprocity` 1,037 lines, `AdaptedCharacters` 1,017 lines, `PadicAvatar` 950 lines, `AlgebraicHeckeCharacters` 636 lines).

**Main objects.**
- `ArtinGalois.ReciprocityTheoremAssembly.ConjugateFrobeniusLemma` (`ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.Statement:7`): given `Fam.AxisWeightMapUnique`, for every odd-prime family datum $(B, D, A : \mathrm{Fam.F0}\,D)$, finite extension $L \ge A.\mathrm{TildeCompositumField}$, prime $P \nmid p$ of $\overline{\mathbb{Z}}$ with Frobenius $f$, and distinct indices $i \neq j \in \mathrm{Fin}\,p$, asserts both that $A.x_j(i, f) = A.x_j(j, f)$ implies $A.\psi(t_i^{-1} f t_i) = A.\psi(t_j^{-1} f t_j)$ and that when $D_P \cap G_F \le G_{\tilde{M}}$, the Frobenius eigenvalues $A.x_j(i, f)$ and $A.x_j(j, f)$ are distinct. *Comparison:* Serre/Weil algebraic Hecke-character $p$-adic avatar separation of conjugate Frobenius eigenvalues in $p$-dimensional induced representations.

**Main theorems.**
- `ArtinGalois.ReciprocityTheoremAssembly.r11_1_holds` (`ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.Main:103`): proves `ConjugateFrobeniusLemma` unconditionally from rank-one reciprocity `N_Recip` and Chebotarev/Grunwald–Wang prime existence `N_Primes`.
- `ArtinGaloisProofs.UnramifiedZpCharacter.unr` (`...UnitImage.UnramifiedCharacterVanishes:43`): every continuous additive $\mathbb{Z}_p$-character on $G_k$ of a totally complex number field $k$ that vanishes on all inertia subgroups vanishes identically on $G_k$ (finiteness of the Hilbert class field).

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (61), `T132 Functoriality.SmallRank.ClassFieldTheory` (46), `Mathlib` (41), `T024 GaloisFields.AutomorphicForms` (23), `T007` (17), `T001` (16), `T054` (14), `T205 GaloisFields.Adeles` (13).
- *Imported by (edges):* `T290 GaloisFields.Assembly` (58), `T022 GaloisFields.Families` (27), `T063 GaloisFields.GaloisRepresentations` (19), `T087 SolubleLayers.AutomorphicForms` (19), `T024 GaloisFields.AutomorphicForms` (16), `T016 SolubleLayers.LinearMethod` (10).
- *Declaration reach:* 1,429 / 1,929 declarations reached from Exit EF (`249 / 306` modules).

**Results fed.** Supplies rank-one algebraic Hecke-character reciprocity, Grunwald–Wang characters, and `r11_1_holds` to `T290`, `T022`, `T063`, `T087`, and `T016` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T137 `ArtinConjecture.GaloisFields.Topology` (269 files, 26,505 lines, 2,089 declarations)

**What it builds.** Constructs arithmetic simplicial-fan triangulations of the positive-definite Hermitian cone (`FanSubdivision` 2,170 lines, `KoecherCells` 1,167 lines, `InvariantFans` 1,128 lines, `Subdivision` 1,085 lines, `SimplicialFans` 882 lines, `InvariantNets` 781 lines, `FanTriangulation` 653 lines, `ConeFan` 583 lines, `TruncationTriangulation` 538 lines), relative singular/cellular chains and cap/cup products (`RelativeChains` 1,725 lines, `ChainPullback` 1,409 lines, `CapProduct` 1,280 lines, `ChainIndependence` 1,094 lines, `TwistedChains` 1,026 lines, `RelativeHomology` 894 lines, `CupProduct` 456 lines), and straight-simplex de Rham cohomology with finite-dimensionality and Poincaré duality nondegeneracy on arithmetic quotients of $\mathrm{GL}_N(\mathbb{A}_K)$ over totally complex fields (`PoincareDuality` 3,069 lines, `DeRhamTheorem` 974 lines, `FiniteDimensionality` 348 lines).

**Main objects.**
- `ArtinGalois.CyclePoincareDualitySplit.FinDimQ` and `Nondeg` (`ArtinConjecture.GaloisFields.Statements.DeRhamDuality.DualCycles:5, 13`): for any totally complex subfield $K \subset \overline{\mathbb{Q}}$, rank $N$, and standard locally symmetric setup $X : \mathrm{Setup}\,K\,N$, `FinDimQ` asserts that closed $q$-forms (`X.Closed0 false`) span a finite-dimensional space modulo straight-simplex de Rham coboundaries (`AreCohomologousForms`); `Nondeg` asserts that on any strict fundamental domain $D \subset X.Z$, a compactly/rapidly-decaying closed $q$-form $\beta$ whose pairing `X.pair D η' β` vanishes against every closed complementary $q'$-form $\eta'$ is cohomologous to $0$. *Comparison:* Ash–Mumford–Rapoport–Tai / Koecher polyhedral reduction theory and Borel–Serre Poincaré/de Rham duality on $\mathrm{GL}_N$ locally symmetric manifolds.

**Main theorems.**
- `ArtinGalois.CyclePoincareDualitySplit.finDimQ_holds : FinDimQ` (`ArtinConjecture.GaloisFields.Topology.FiniteDimensionality.DeRhamCohomology:11`) and `nondeg_holds : Nondeg` (`...PoincareDuality.Nondegeneracy:11`): prove finite-dimensionality and Poincaré pairing nondegeneracy on straight-simplex de Rham cohomology.
- `ArtinGalois.SmallRelativeCycleSubdivision.relativeChainAssembly_holds` (`...RelativeChains.Assembly:37`): proves `IndependenceOfFanRays`, establishing ray-subdivision independence of relative fundamental cycles and homology of labelled cap products.

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (90), `T152 GaloisFields.Analysis` (29), `T024 GaloisFields.AutomorphicForms` (26), `T413 GaloisFields.Lattices` (17), `Mathlib` (16), `T201 GaloisFields.HomologicalAlgebra` (16), `T290` (9), `T398` (8).
- *Imported by (edges):* `T016 SolubleLayers.LinearMethod` (31), `T290 GaloisFields.Assembly` (11), `T087 SolubleLayers.AutomorphicForms` (8), `T152 GaloisFields.Analysis` (7), `T098` (6), `T433` (4).
- *Declaration reach:* 1,904 / 2,089 declarations reached from Exit EF (`259 / 269` modules).

**Results fed.** Supplies Koecher/Voronoi fan triangulations, relative fundamental chains, and Poincaré duality to `T290`, `T087`, and `T016` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T290 `ArtinConjecture.GaloisFields.Assembly` (130 files, 9,005 lines, 517 declarations)

**What it builds.** The Stage 1 wiring hub (`InductionBaseChange` 1,376 lines, `MainTheorems` 1,233 lines, `HidaFamilies` 992 lines, `Lifts` 834 lines, `LargeScalars` 822 lines, `StrongArtinGalois` 660 lines, `BaseChange` 552 lines, `CyclicBaseChange` 371 lines, `FundamentalChain` 362 lines, `StrongArtin` 334 lines, `LocalTheory` 294 lines, `PrimeRankTowers` 293 lines), connecting the analytic converse/trace-formula/twisted-nonvanishing theorems (`T023`, `T059`), cohomological forms (`T024`), Hida families (`T022`), Galois representations (`T063`), class field theory (`T133`), and $p$-adic Hodge theory (`T119`) into `MainTheoremsOfInducibility`, `SingleFormTheoremOfInputs`, and `JHead`, which `T334` and `T234` consume to close `ArtinGalois.Head.Main`.

**Main objects.**
- `ArtinGalois.InductionBaseChangeConclusions.MainTheoremsOfInducibility`, `SingleFormTheoremOfInputs`, and `JHead` (`ArtinConjecture.GaloisFields.Statements.BaseChange.Conclusions:10, 12, 13`): `MainTheoremsOfInducibility` reduces `TopX.MainTheoremsAbstractFields` (Stage 1 `Head.Main`) to local–global inputs `Lent`, `Lent2`, $\overline{\mathbb{Q}}$-embedding `TopJ`, and `GaloisInducibilityHypothesis`; `SingleFormTheoremOfInputs` proves `FieldTowers.A01' ∧ SingleFormBaseChange` from tensor products on solvable towers, prime-rank twisted nonvanishing (`TowerMembersOftenGood`, `InducedOftenGoodPrimeRank`, `GoodEnlarge'`), and induced continuation; `JHead` combines them with `BEnd.TheoremB0_3'` (from Hida families) to output `TopX.MainTheoremsAbstractFields ∧ SingleFormBaseChange`. *Comparison:* top-level dependency-injection interface of Stage 1.

**Main theorems.**
- `auxiliaryFactsOfAutomorphicInputs_holds`, `mainTheoremsOfInducibility_holds`, `singleFormTheoremOfInputs_holds`, and `jHead_holds` (`ArtinConjecture.GaloisFields.Assembly.InductionBaseChange.Main:139, 303, 539, 713`): prove the four Stage 1 assembly implications unconditionally.
- `ArtinGalois.ContinuousJetModels₂.largeFieldHypothesesOfContinuousJets_holds` (`...Assembly.Germs.ContinuousJetModels:44`): discharges the large-field continuous-jet lattice hypotheses for Stage 1 Galois-family reciprocity.

**Links.**
- *Imports out (edges):* `T022 GaloisFields.Families` (182), `T024 GaloisFields.AutomorphicForms` (133), `T063 GaloisFields.GaloisRepresentations` (110), `T098 GaloisFields.Statements` (101), `T023 GaloisFields.LFunctions` (70), `T133 GaloisFields.ClassFieldTheory` (58), `T204 GaloisFields.Algebra` (34), `T152 GaloisFields.Analysis` (26), `T180` (24), `T274` (17), `T119` (16).
- *Imported by (edges):* `T016 SolubleLayers.LinearMethod` (51), `T023 GaloisFields.LFunctions` (33), `T024 GaloisFields.AutomorphicForms` (27), `T087 SolubleLayers.AutomorphicForms` (22), `T063 GaloisFields.GaloisRepresentations` (18), `T170 AllFieldsProofs.AdelicLevels` (15).
- *Declaration reach:* 423 / 517 declarations reached from Exit EF (`113 / 130` modules).

**Results fed.** Master Stage 1 assembly hub feeding `T334`/`T016`/`T234` (`ArtinSoluble.L.heads`) and `T011` (`EF.heads`) $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T320 `ArtinConjecture.GaloisFields.LieTheory` (63 files, 7,099 lines, 845 declarations)

**What it builds.** Proves the Weyl integration formulas and trace-polynomial moment filtrations for the compact symplectic group $\mathrm{USp}(2n)$ (`WeylIntegrationSymplectic` 2,386 lines, `CompactSymplecticTorus` 555 lines) and special unitary group $\mathrm{SU}(N)$ (`WeylIntegrationSpecialUnitary` 2,371 lines), together with Lie-algebra lowering stability on exterior-power weight spaces (`ExteriorWeightSpace` 1,477 lines) and Chevalley–Eilenberg cochains (`ChevalleyEilenberg` 310 lines).

**Main objects.**
- `ArtinGalois.BaseChangeLemmaOfInputs.WeylSymplecticInput` and `EWeylSU` (`ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration:14, 23, 24`): assert that for every polynomial $F$ in matrix power traces $\operatorname{Tr}(g^m)$ and $\overline{\operatorname{Tr}(g^m)}$ on the compact symplectic group $\mathrm{USp}(2n)$ (respectively $\mathrm{SU}(N)$), the normalized Haar integral equals the Weyl torus average
  $$\int_{\mathrm{USp}(2n)} F(g)\,d\mu(g) = \frac{1}{2^n n!} \int_{(S^1)^n} F\bigl(\mathrm{diag}(e^{i\theta_1}, e^{-i\theta_1}, \dots)\bigr)\,\bigl|\Delta_{\mathrm{Sp}}(\theta)\bigr|^2\,d\theta.$$
  *Comparison:* classical Hermann Weyl compact-group integration formula for $\mathrm{USp}(2n)$ and $\mathrm{SU}(N)$, used to compute random-matrix / Frobenius-moment expectations of $L$-function Euler factors (`MeanOne`).

**Main theorems.**
- `ArtinGalois.BaseChangeLemmaOfInputs.weylSymplecticInput_holds` (`ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.Main:74`) and `WeylIntegrationSpecialUnitary.Main`: prove the $\mathrm{USp}(2n)$ and $\mathrm{SU}(N)$ Weyl integration formulas via Casimir/Laplacian self-adjointness and highest-weight filtration spans `WeightFiltrationSpan`.

**Links.**
- *Imports out (edges):* `Mathlib` (32), `T098 GaloisFields.Statements` (9), `T024` (2), `T048`, `T199`, `T023`, `T224` (1 each).
- *Imported by (edges):* `T024 GaloisFields.AutomorphicForms` (3), `T023 GaloisFields.LFunctions` (3), `T078`, `T087`, `T016` (2 each), `T180` (1).
- *Declaration reach:* 818 / 845 declarations reached from Exit EF (`63 / 63` modules).

**Results fed.** Supplies compact-group Weyl integration for Asai/symplectic/unitary Euler-factor moment bounds in `T023` and `T024` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T152 `ArtinConjecture.GaloisFields.Analysis` (193 files, 22,295 lines, 1,501 declarations)

**What it builds.** Analytic differential-form, theta-series, contour-shift, and kernel estimates supporting both locally symmetric Sczech–Kronecker/ray forms and analytic $L$-function bounds (`HermitianConeKernel` 1,668 lines, `RelativeWhitneyForms` 1,571 lines, `KoszulVinberg` 1,356 lines, `ThetaSeries` 1,355 lines, `RayForm` 1,334 lines, `GaussianCocycle` 1,282 lines, `ShuffleTriangulation` 1,180 lines, `WhitneyForms` 1,034 lines, `SegmentHomotopy` 998 lines, `ConeRadialIntegration` 952 lines, `IntegralEstimates` 940 lines, `DifferentialForms` 839 lines, `EntireFunctionBounds` 742 lines, `SpectralTheorem` 742 lines, `Gallagher` 739 lines, `ResidueExpansion` 713 lines, `HankelVandermonde` 634 lines, `ContourShifts` 633 lines, `StokesOnSimplices` 570 lines, `PhaseRigidity` 559 lines, `LandauLemma` 380 lines).

**Main objects.**
- `ArtinGalois.ConeSegmentHomotopy.segΩ` and `SegmentHomotopyGrowth` (`ArtinConjecture.GaloisFields.Statements.ZetaCocycle.SegmentHomotopy:84`): for a closed $(m+1)$-form $\eta$ on the positive-definite Hermitian cone $X.\mathrm{cone}$, `segΩ X η` is a smooth two-point homotopy $m$-form on $X.\mathrm{cone} \times X.\mathrm{cone}$ satisfying $d(\mathrm{seg}\Omega(X,\eta,a))_{(x_1,x_2)} = \pi_1^*\eta_a - \pi_2^*\eta_a$; `SegmentHomotopyGrowth` asserts uniform polynomial cone-growth bounds `TwoVariableFormGrowth X M (segΩ X η)` from `Z.EtaGr2`. *Comparison:* Koszul–Vinberg geodesic/segment Poincaré-lemma operator on convex cones with tempered growth up to the boundary.

**Main theorems.**
- `ArtinGalois.ConeSegmentHomotopy.segGP_holds : SegmentHomotopyGrowth` (`ArtinConjecture.GaloisFields.Analysis.SegmentHomotopy.Main:20`) and `kerBdS_holds` (`...HermitianConeKernel.Main:5`): prove polynomial cone-growth bounds for the segment homotopy operator and Hermitian cone heat/integral kernels.

**Links.**
- *Imports out (edges):* `Mathlib` (96), `T098 GaloisFields.Statements` (40), `T048 ForMathlib` (15), `T024` (8), `T137` (7), `T023`, `T413` (4 each), `T201` (2).
- *Imported by (edges):* `T137 GaloisFields.Topology` (29), `T290 GaloisFields.Assembly` (26), `T023 GaloisFields.LFunctions` (24), `T024 GaloisFields.AutomorphicForms` (12), `T224 GaloisFields.HarmonicAnalysis` (10), `T087 SolubleLayers.AutomorphicForms` (6).
- *Declaration reach:* 1,412 / 1,501 declarations reached from Exit EF (`179 / 193` modules).

**Results fed.** Supplies cone segment homotopies, Whitney forms, and Gallagher/Landau/Phragmén–Lindelöf contour bounds to `T137`, `T023`, `T024`, and `T290` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T204 `ArtinConjecture.GaloisFields.Algebra` (150 files, 15,359 lines, 916 declarations)

**What it builds.** Commutative algebra of complete local and formal power-series rings needed for Hida families and Galois deformation normalization: excellence and normality of adic completions (`Excellence` 2,711 lines, `CompletedLocalRings` 1,619 lines, `AdicCompletion` 462 lines), flatness and conductor bounds of finite extensions of `MvPowerSeries` over DVRs (`PowerSeriesNormality` 2,591 lines, `RegularPowerSeries` 1,414 lines, `PowerSeries` 539 lines), and twisted semilinear traces and derivations at special primes (`FixedPointDerivations` 1,423 lines, `SemilinearTrace` 1,259 lines, `Derivations` 887 lines, `TwistedTrace` 324 lines).

**Main objects.**
- `ArtinGalois.ReciprocityTheoremAssembly.NormalOfFlatValuation` and `CompletionNormalOfParts` (`ArtinConjecture.GaloisFields.Algebra.Excellence.Statement:15, 24`): `NormalOfFlatValuation` states that a reduced local Noetherian flat algebra $A$ over a normal Noetherian domain $T$ whose integral closure in $\mathrm{Frac}(A)$ is absorbed by a nonzero $\delta \in T$ and whose fibers modulo height-one primes $\mathfrak{q} \triangleleft T$ are reduced is itself an integrally closed domain; `CompletionNormalOfParts` deduces normality of $\mathfrak{p}$-adic completions from Noether normalization and characteristic-$0$/$p$ reducedness. *Comparison:* Serre $R_1 + S_2$ / Nagata–Grothendieck excellence criterion for preservation of normality under completion of local rings (EGA IV$_2$ §7.8).
- `ArtinGalois.FA.PowerSeriesExtensionFlat` (`...Algebra.PowerSeriesNormality.Statements:8`): for any unramified local extension $f : O \to W$ of complete characteristic-zero DVRs ($f(\mathfrak{m}_O) W = \mathfrak{m}_W$, $O/\mathfrak{m}_O$ finite) and any $d \in \mathbb{N}$, $W[[X_1,\dots,X_d]]$ is flat over $O[[X_1,\dots,X_d]]$. *Comparison:* completed scalar-extension flatness on multivariable Iwasawa power-series rings.

**Main theorems.**
- `ArtinGalois.ReciprocityTheoremAssembly.completionNormalOfParts_holds` (`ArtinConjecture.GaloisFields.Algebra.Excellence.Main:4`), `powerSeriesExtensionFlat_holds`, `conductorOfFlat_holds` (`...PowerSeriesNormality.FlatnessAndConductor:43, 45`), and `FA.regular_power_series_setup_holds` (`...RegularPowerSeries.Main:7`): prove completion normality, flatness and conductor preservation of $O[[X_1,\dots,X_d]] \to W[[X_1,\dots,X_d]]$, and `TwistedTraceHypothesesSpecialPrime`.

**Links.**
- *Imports out (edges):* `Mathlib` (77), `T048 ForMathlib` (32), `T221 SolubleLayers.Algebra` (14), `T098` (9), `T082 AlgebraicGeometry...Theorems.Algebra` (9), `T119` (7), `T058` (2), `T192` (1).
- *Imported by (edges):* `T290 GaloisFields.Assembly` (34), `T063 GaloisFields.GaloisRepresentations` (24), `T016 SolubleLayers.LinearMethod` (21), `T022 GaloisFields.Families` (15), `T087`, `T098` (9 each).
- *Declaration reach:* 755 / 916 declarations reached from Exit EF (`138 / 150` modules).

**Results fed.** Supplies excellence/completion-normality and power-series flatness to `T022`, `T063`, `T290`, and `T016` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T224 `ArtinConjecture.GaloisFields.HarmonicAnalysis` (134 files, 13,368 lines, 711 declarations)

**What it builds.** Proves Poisson-summation decay at $r \to 0^+$ for Hermitian theta series (`ThetaPoisson` 1,118 lines), hypercontractivity and moment bounds for polynomials on compact groups (`EulerProductMeans` 1,316 lines, `Hypercontractivity` 1,276 lines, `CompactGroupPolynomials` 998 lines, `CauchySchwarzBound` 989 lines, `ClassFunctions` 882 lines, `LocalMoments` 347 lines), Hessenberg unipotent Fourier identities (`HessenbergFourier` 794 lines), and weak eigenfunction extraction from spherical spectral disintegration (`KernelVectors` 1,914 lines, `SpectralDisintegration` 1,554 lines, `SpectralFibres` 1,477 lines).

**Main objects.**
- `ArtinGalois.Z.ThetaDecayAtZero` (`ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries:24`): for every nonempty finite index set $J$, good test fraction $\alpha : \mathrm{Frac}\,J$, compact subset $C \subseteq \mathrm{Dom}(J)$ of positive-definite Hermitian forms, and exponent $M \in \mathbb{N}$, there exists $c \in \mathbb{R}$ such that $\|\theta_\alpha(r H, A)\| \le c \cdot r^M$ for all $H \in C$, $\|A\| \le 1$, and $0 < r \le 1$. *Comparison:* rapid $O(r^M)$ vanishing at $0$ of zero-mean/spherical-harmonic weighted Hermitian theta series via Poisson summation.

**Main theorems.**
- `ArtinGalois.Z.thetaDecayAtZero_holds : ThetaDecayAtZero` (`ArtinConjecture.GaloisFields.HarmonicAnalysis.ThetaPoisson.DecayAtZero:5`), `compactGroupLemmaOfMoments_holds : CompactGroupLemmaOfMoments` (`...CompactGroupPolynomials.MeanConclusion:15`), and `weakEigenfunctionOfSphericalClosure_holds` (`...SpectralDisintegration.MainKey:5`).

**Links.**
- *Imports out (edges):* `Mathlib` (38), `T048 ForMathlib` (19), `T098 GaloisFields.Statements` (17), `T152 GaloisFields.Analysis` (10), `T023` (5), `T024` (4), `T199`, `T422` (3 each).
- *Imported by (edges):* `T023 GaloisFields.LFunctions` (13), `T087 SolubleLayers.AutomorphicForms` (4), `T059`, `T290` (3 each), `T320`, `T016` (1 each).
- *Declaration reach:* 404 / 711 declarations reached from Exit EF (`63 / 134` modules).

**Results fed.** Supplies theta rapid decay at $0$, compact-group polynomial moment bounds, and spectral disintegration to `T023`, `T024`, `T290`, and `T087` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T433 `ArtinConjecture.GaloisFields.Combinatorics` (24 files, 2,519 lines, 175 declarations)

**What it builds.** Proves the Littlewood and truncated Cauchy Schur-function summation identities needed for unramified Asai and Casselman–Shalika local period evaluations (`SchurFunctions` 923 lines), ordered simplicial-cone subdivisions (`OrderedSubdivision` 1,120 lines), and finite configuration counts (`ConfigurationCounts` 476 lines).

**Main objects.**
- `ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodSum.WeightedLittlewoodIdentity` (`ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.AsaiPeriodSum:27`): for $m \in \mathbb{N}$, Satake parameters $\alpha_0,\dots,\alpha_m \in \mathbb{C}$ with $|\alpha_i| \le 1$, and $q > 1$, the Schur-character sum over antitone tuples $b : \mathrm{Fin}\,m \to \mathbb{N}$ pinned at $b_m = 0$ evaluates to the unramified Asai/Flicker Euler factor:
  $$\sum_{b_0 \ge \dots \ge b_{m-1} \ge 0} q^{-\sum_{i=0}^{m-1} b_i} s_{(b_0,\dots,b_{m-1},0)}(\alpha_0,\dots,\alpha_m) = \frac{1 - q^{-(m+1)}\prod_{i=0}^m \alpha_i}{\prod_{i=0}^m (1 - \alpha_i q^{-1}) \prod_{0 \le i < j \le m} (1 - \alpha_i \alpha_j q^{-2})}.$$
  *Comparison:* classical Littlewood Schur-function identity producing the unramified Flicker/Asai $L$-factor on $\mathrm{GL}_{m+1}$ over an unramified quadratic extension of local fields.

**Main theorems.**
- `weightedLittlewoodIdentity_holds` (`ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.LittlewoodIntegerWeights:37`), `cauchyTr_holds : CauchyTr` (`...TruncatedCauchy:8`), and `OrderedSubdivision.Main` (`FanOrdering.generic`).

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (11), `Mathlib` (4), `T137 GaloisFields.Topology` (4), `T019 Functoriality.SmallRank.LFunctions` (4), `T151`, `T048` (1 each).
- *Imported by (edges):* `T137 GaloisFields.Topology` (7), `T023`, `T078`, `T087` (2 each).
- *Declaration reach:* 145 / 175 declarations reached from Exit EF (`20 / 24` modules).

**Results fed.** Supplies the unramified Asai/Rankin–Selberg Schur-function Euler-factor identities to `T078`, `T023`, `T087` and ordered fan subdivisions to `T137` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T500 `ArtinConjecture.GaloisFields.Valuations` (6 files, 920 lines, 52 declarations)

**What it builds.** Proves that on a normal Noetherian domain $\Lambda$ finite and torsion-free over a mixed-characteristic formal power-series ring $W[[X_1,\dots,X_e]]$ ($W$ a complete characteristic-zero DVR with $p \in \mathfrak{m}_W$), every height-one prime $Q \triangleleft \Lambda$ containing $p$ has its discrete valuation `valAt p Q` recovered as the limit of valuations along a sequence of finite-order-character specializations $X_i \mapsto \zeta_{j,i} - 1$ into an algebraically closed valued extension $(C, v)$ (`PointsOverMixedCharacteristicDVR`).

**Main objects.**
- `ArtinGalois.FA.valAt` and `PointsOverMixedCharacteristicDVR` (`ArtinConjecture.GaloisFields.Algebra.TwistedTrace.Statement:59, 64`): $\mathrm{valAt}_p(Q, g) := \mathrm{ord}_Q(g) / \mathrm{ord}_Q(p) \in \mathbb{R}$, and `PointsOverMixedCharacteristicDVR` asserts the existence of $W$-algebra homomorphisms $x_j : \Lambda \to C$ with $1 + x_j(X_i)$ a root of unity, $v(x_j(X_i)) < 1$, and $\lim_{j \to \infty} v(x_j(g)) = p^{-\mathrm{valAt}_p(Q, g)}$ for every $g \in \Lambda \setminus \{0\}$. *Comparison:* classical Gauss-norm / arithmetic-point approximation of $\varpi$-adic valuations on Iwasawa algebras $W[[X_1,\dots,X_e]]$ by roots of unity $\zeta_{p^j} - 1 \to 0$ towards the boundary of the open unit polydisc.

**Main theorems.**
- `ArtinGalois.FA.gauss_norm_lemma_holds : PointsOverMixedCharacteristicDVR` (`ArtinConjecture.GaloisFields.Valuations.GaussNorm.Main:11`), using multiplicative valuation uniqueness at height-one primes (`F8A_gauss.w_eq`).

**Links.**
- *Imports out (edges):* `Mathlib` (2), `T048 ForMathlib` (2), `T204 GaloisFields.Algebra` (1), `T221 SolubleLayers.Algebra` (1).
- *Imported by (edges):* `T290 GaloisFields.Assembly` (1).
- *Declaration reach:* 52 / 52 declarations reached from Exit EF (`6 / 6` modules).

**Results fed.** Supplies arithmetic torsion-point Gauss-norm approximation on Iwasawa extensions to `T290` (`GaloisFields.Assembly`) $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T501 `ArtinConjecture.GaloisFields.FieldTheory` (13 files, 907 lines, 60 declarations)

**What it builds.** Basic Galois-theoretic lemmas on composita of solvable/abelian/prime-degree field towers inside $\overline{\mathbb{Q}}$ (`GaloisLayers` 440 lines, `CyclicTowers` 254 lines, `AbelianTower` 110 lines, `LimitFields` 55 lines, `Embeddings` 48 lines), showing that prime-degree Galois step chains push forward to composita and that fields containing $\mathbb{Q}(\mu_p)$ for odd $p$ are totally complex.

**Main objects.**
- `ArtinGaloisProofs.CyclicTowerBaseChangeForm.sub` and `img` (`ArtinConjecture.GaloisFields.FieldTheory.CyclicTowers.TotallyComplexChain:88`): pushforward operations transporting intermediate fields of $B/A$ to intermediate fields of $K'/K$ along field inclusions in `DworkFamily.St.Fld`. *Comparison:* standard Galois intermediate-field translation along composita.

**Main theorems.**
- `ArtinGalois.GaloisTowerLayers.layer_holds : Layer` (`...GaloisLayers.CompositumLayers:6`), `chainAb_holds : ChainAb` (`...AbelianTower.Main:6`), `tower_chain` (`...TotallyComplexChain:143`), and `totCx` (`...TotallyComplexChain:187`, $p \neq 2 \wedge \mathbb{Q}(\mu_p) \le K \Rightarrow \mathrm{IsTotallyComplex}\,K$).

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (5), `Mathlib` (3), `T024 GaloisFields.AutomorphicForms` (3), `T290` (1), `T001` (1).
- *Imported by (edges):* `T023 GaloisFields.LFunctions` (2), `T024 GaloisFields.AutomorphicForms` (2), `T063`, `T016` (1 each).
- *Declaration reach:* 23 / 60 declarations reached from Exit EF (`3 / 13` modules).

**Results fed.** Supplies cyclic/abelian tower closure lemmas to `T023`, `T024`, `T063`, and `T016` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T504 `ArtinConjecture.GaloisFields.Heights` (6 files, 890 lines, 96 declarations)

**What it builds.** Constructs archimedean/adelic projective line heights `htCos K ℓ σ x` on the positive-definite Hermitian symmetric space `PosDefHermitianCell E N`, proves Northcott local finiteness, adelic double-coset countability, and orientation on Ash's well-rounded retract cells (`WellRoundedCells` 890 lines), discharging `RCt.GeoOf`, `HtAll`, `CountableCosetsGL`, and `OrientationGL`.

**Main objects.**
- `ArtinGaloisProofs.htFac` and `htCos` (`ArtinConjecture.GaloisFields.Heights.WellRoundedCells.HeightGeometry:23, 30`): adelic height scaling factor `htFac γ ℓ σ > 0` and coset height function satisfying $\mathrm{htCos}_K(\ell, \sigma, x) = \mathrm{archimedeanHeight}(\gamma \cdot x, \gamma \ell) \cdot \mathrm{htFac}(\gamma, \ell, \sigma)$ for $\gamma \in \mathrm{GL}_N(E)$. *Comparison:* Ash's minimal-vector / Arakelov-style Hermitian lattice height defining the well-rounded spine of $\mathrm{GL}_N(\mathbb{A}_E)$ (Ash 1984).

**Main theorems.**
- `ArtinGalois.RCt.htAll_holds : HtAll`, `cosetCountability_holds : CountableCosetsGL` (`...HeightsAndCountability:232, 240`), `cell_orientation_holds : OrientationGL` (`...Orientation:72`), and `geoOf_holds : GeoOf` (`...HeightGeometry:106`).

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (5), `T042 Functoriality.SmallRank.RealGroups` (3), `T469 Functoriality.SmallRank.Heights` (2), `T242`, `T116`, `T001`, `T407`, `T048` (1 each).
- *Imported by (edges):* `T022 GaloisFields.Families` (10), `T101`, `T024` (1 each).
- *Declaration reach:* 59 / 96 declarations reached from Exit EF (`6 / 6` modules).

**Results fed.** Supplies well-rounded spine cell geometry to `T022` (`GaloisFields.Families`) and `T024` (`AutomorphicForms`) $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T023 `ArtinConjecture.GaloisFields.LFunctions` (1,674 files, 190,999 lines, 12,013 declarations)

**What it builds.** The analytic $L$-function, converse-theorem, Rankin–Selberg, Asai/Flicker, and twisted-nonvanishing engine of Stage 1. Its subfolders cover Rankin–Selberg and Flicker–Asai zeta-integral unfolding, functional equations, $\varepsilon$-factors, and vertical-strip convexity/high-rank bounds (`SpectralDensity` 4,669 lines, `AsaiGrowth` 3,628 lines, `HighRankBound` 3,517 lines, `EpsilonFactors` 3,259 lines, `ZetaIntegralUnfolding` 3,148 lines, `SquareIntegralRepresentation` 3,123 lines, `RankinSelbergBounds` 2,327 lines, `FamilyFunctionalEquation` 2,262 lines, `FunctionalEquation` 2,244 lines, `FlickerIntegrals` 2,129 lines, `ZetaIntegralEntire` 2,060 lines, `Doubling` 1,862 lines, `LocalFunctionalEquation` 1,818 lines) together with Cogdell–Piatetski-Shapiro style converse-theorem Hankel/monomial line shifts and mean-value nonvanishing of abelian/prime-rank tower twists (`DiagramShift` 3,569 lines, `FactorApproximation` 2,655 lines, `CutoffOperators` 2,633 lines, `MomentBounds` 2,539 lines, `InducedDatumComparison` 2,416 lines, `BracketIntegral` 2,342 lines, `TwistComparison` 2,209 lines, `WickPairings` 2,184 lines, `MainTermExpansion` 2,122 lines, `HorizontalSegments` 2,072 lines, `MeanValueAssembly`, `TwistedNonvanishing`).

**Main objects.**
- `ArtinGalois.Pair.Dat`, `Pair.IsSum`, and `TwistedNonvanishingTowers₂.Twist` (`ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums:8, 26`, `...TwistedNonvanishing.Defs:44`): `Dat F` encodes Frobenius-power Satake trace sequences `Pl F → ℕ → ℂ`; `IsSum S` characterizes unitary spherical real isobaric sums; `Twist k k' L K hS` packages a spherical cusp form $B$ on $K$ inside an abelian-by-Galois field tower $k \le k' \le K \le L$ together with a finite bad-place set $\Sigma \subset \mathrm{Pl}(k)$ containing all ramified places of $B$ and $L/k$. *Comparison:* analytic Satake-trace datum and twist-tower configuration for proving weak automorphic induction/base change by nonvanishing of twisted Rankin–Selberg / Asai moments.
- `ArtinGalois.OftenGoodEnlargement.A1Side` and `MonomialIntegralShift.Final` (`...Assembly.PrimeRankTowers.TowerSide:17`, `...LFunctions.MeanValueStatements.MainProposition:5`): `A1Side` asserts that the analytic and local–global inputs imply the four prime-rank twisted-nonvanishing and continuation clauses `TowerMembersOftenGood ∧ InducedOftenGoodPrimeRank ∧ GoodEnlarge' ∧ InducedContinuationUnderHyp`; `Final` is `HankelTransformContinuation.PairContinuationOfOftenGood`, deducing analytic continuation and functional equation of induced pairs from frequent good twists. *Comparison:* analytic mean-value / Hankel-transform converse mechanism replacing unknown GL$(m)$ twists for $m \ge 2$ by averages over prime-rank CM/abelian tower families.

**Main theorems.**
- `ArtinGalois.MonomialIntegralShift.final_holds : Final` (`ArtinConjecture.GaloisFields.LFunctions.MeanValueAssembly.Main:6`), `a1Side_holds : A1Side` (`...VerticalStripBounds.SideConditions:66`), and `ArtinGalois.RamifiedAssemblyDischarged.ramifiedPlacesReducedAssembly_holds` (`...VerticalStripBounds.RamifiedPlacesConclusion:64`): prove the Hankel pair-continuation theorem, the four prime-rank `OftenGood` twisted-nonvanishing clauses, and local-parameter determination at ramified places from pole absence/matching.

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (382), `T048 ForMathlib` (138), `T078 GaloisFields.PadicGroups` (124), `T024 GaloisFields.AutomorphicForms` (114), `T063 GaloisFields.GaloisRepresentations` (108), `Mathlib` (105), `T035 Functoriality.Statements` (47), `T001 Functoriality.SmallRank.AutomorphicForms` (42).
- *Imported by (edges):* `T087 SolubleLayers.AutomorphicForms` (121), `T024 GaloisFields.AutomorphicForms` (78), `T290 GaloisFields.Assembly` (70), `T059 GaloisFields.TraceFormula` (46), `T016 SolubleLayers.LinearMethod` (41), `T063 GaloisFields.GaloisRepresentations` (36), `T334 SolubleLayers.Main` (18).
- *Declaration reach:* 9,400 / 12,013 declarations reached from Exit EF; 2 declarations reached from Exit Layers (`1,259 / 1,674` modules).

**Results fed.** Second-largest topic of `GaloisFields`, supplying `A1Side` and `Final` to `T290` (`SingleFormTheoremOfInputs`, `JHead`), `T087` (`X.A12.*`), `T334`, and `T016` $\to$ Exit EF and Exit Layers (23/29 upward trace; 18/26 import closure).

#### T180 `ArtinConjecture.GaloisFields.RealGroups` (175 files, 17,878 lines, 1,544 declarations)

**What it builds.** Archimedean representation theory and harmonic analysis on $\mathrm{GL}_N(\mathbb{C})$ and $\mathrm{GL}_N(\mathbb{R})$: Gindikin's cone $\Gamma$-integral (`GindikinIntegral` 1,806 lines), orthogonal/unitary matrix averages and orbital decay (`OrthogonalIntegrals` 1,708 lines, `UnitaryAverages` 1,248 lines, `OrbitDecay` 983 lines), minimal $K$-types, cohomological highest weights, Capelli differential operators, and archimedean Whittaker injectivity (`CohomologicalWeights` 1,523 lines, `WhittakerInjectivity` 1,315 lines, `PositiveHermitianCone` 1,238 lines, `SymmetricSpaceMinors` 1,234 lines, `KTypes` 1,210 lines, `ConvolutionFixedVector` 1,132 lines, `KTypeHighestWeight` 985 lines, `CapelliOperator` 697 lines, `ArchimedeanConductor` 653 lines).

**Main objects.**
- `ArtinGalois.Z.SchurLemmaGindikinIntegral` (`ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries:72`): asserts that for $\operatorname{Re} s > r$ and $x \in X.\mathrm{cone}$, the cone integral of $(\det x' / \det x)^s e^{-\sum_\sigma \operatorname{Tr} u(x,x')} \det(du) \, Q_{a,b}(x,x')$ over $x' \in X.\mathrm{cone}$ equals $\delta_{a,b} \, X.\mathrm{gam}(s)$ (diagonal scalar $\Gamma$-factor by Schur's lemma on $K_\infty$-types). *Comparison:* Gindikin–Wishart matrix $\Gamma$-integral on the cone of positive-definite Hermitian matrices.
- `ArtinGalois.HarmonicFormComparison.KTypeInjectiveStatement` (`...Statements.KTypes.WithoutMultiplicityOne:19`): injectivity of the harmonic $K_\infty$-type cochain comparison map extracting the archimedean Langlands parameter $(k_a, u_a)$ (with $\operatorname{Re} u_a = 0$ and $k_a = \pm(\rho + \nu)_a$) of a unitary cohomological cuspidal representation $\Pi$ of $\mathrm{GL}_N(\mathbb{A}_K)$. *Comparison:* Vogan–Zuckerman / Clozel determination of the archimedean Weil parameter of a cohomological representation of $\mathrm{GL}_N(\mathbb{C})$.

**Main theorems.**
- `ArtinGalois.Z.gindikinIntegral_holds : SchurLemmaGindikinIntegral` (`ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.Main:7`), `kTypeInjectiveStatement_holds : KTypeInjectiveStatement` (`...KTypes.Injectivity:17`), and `unitaryAverageDecayClaim_holds` (`...UnitaryAverages.Decay:4`).

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (40), `Mathlib` (39), `T001 Functoriality.SmallRank.AutomorphicForms` (16), `T048 ForMathlib` (11), `T024` (8), `T042 Functoriality.SmallRank.RealGroups` (5), `T199` (4), `T023` (2).
- *Imported by (edges):* `T024 GaloisFields.AutomorphicForms` (34), `T290 GaloisFields.Assembly` (24), `T087`, `T022` (7 each), `T059` (5), `T016` (4).
- *Declaration reach:* 996 / 1,544 declarations reached from Exit EF (`121 / 175` modules).

**Results fed.** Supplies archimedean $K$-type parameter identification, Gindikin cone integrals, and unitary orbital decay to `T024`, `T290`, `T087`, and `T059` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T199 `ArtinConjecture.GaloisFields.RepresentationTheory` (126 files, 15,843 lines, 1,125 declarations)

**What it builds.** Algebraic representation theory of $\mathrm{GL}_N$ and finite groups: algebraic Weyl modules, duals, integral coefficient lattices, and arithmetic weight shifts $(b - i)(1 - \kappa)$ (`WeylModules` 896 lines, `WeylModuleDual` 994 lines, `WeylModule` 846 lines, `WeylModuleLattice` 830 lines, `CoefficientLattice` 1,226 lines, `TorusWeights` 1,152 lines, `PolynomialRepresentations` 630 lines), local polynomial trace means on compact groups (`LocalPolynomials` 3,597 lines, `WeylIntegralMean` 1,878 lines, `ClassFunctionDegree` 1,119 lines), and Brauer's theorem expressing every finite-group character as a $\mathbb{Z}$-linear combination of characters induced from nilpotent/quasi-elementary subgroups (`BrauerInduction` 329 lines, `Burnside` 39 lines).

**Main objects.**
- `ArtinGaloisProofs.e_brauer.mem` and `BrauerInductionData.field` (`ArtinConjecture.GaloisFields.RepresentationTheory.BrauerInduction.BrauerTheorem:15`, `...FixedFieldsAndAverages:57`): `mem` proves $\operatorname{Tr}\circ\,\sigma \in \mathrm{NilpotentMonomialSpan}(\Gamma)$ for every finite-group matrix representation $\sigma : \Gamma \to \mathrm{GL}_d(\mathbb{C})$; `field` realizes nilpotent subgroups $H \le \mathrm{Gal}(L/F)$ as nilpotent-layer intermediate number fields $F \le M \le L$. *Comparison:* classical Brauer induction theorem (1947), which yields meromorphy and — once monomial/solvable cases are automorphic — holomorphy of Artin $L$-functions.

**Main theorems.**
- `ArtinGaloisProofs.e_brauer.mem` (`...BrauerInduction.BrauerTheorem:15`), `ArtinGalois.ConditionalImplications.coreBoundOfLocalFactorMean_holds` (`...LocalPolynomials.Main:6`), and `WeylModules.ExtendedWeightDatum` (`lam_eq`, `lam_zero`).

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (31), `Mathlib` (31), `T048 ForMathlib` (10), `T413 GaloisFields.Lattices` (9), `T022` (5), `T151` (5), `T001` (4), `T023` (2).
- *Imported by (edges):* `T023 GaloisFields.LFunctions` (9), `T290 GaloisFields.Assembly` (8), `T024 GaloisFields.AutomorphicForms` (8), `T016 SolubleLayers.LinearMethod` (7), `T087` (6), `T063` (5).
- *Declaration reach:* 885 / 1,125 declarations reached from Exit EF (`97 / 126` modules).

**Results fed.** Supplies Brauer induction, algebraic Weyl-module lattices, and local polynomial factor means to `T022`, `T023`, `T024`, `T290`, and `T016` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T201 `ArtinConjecture.GaloisFields.HomologicalAlgebra` (151 files, 15,541 lines, 1,384 declarations)

**What it builds.** Proves the pro-$p$ inverse-limit Fitting/ordinary-idempotent lifting theorem for finite-matrix chain complexes (`IdempotentComplexes` 1,223 lines, `FittingIdempotent` 906 lines, `IdempotentSummand` 576 lines, `MatrixComplexes` 546 lines, `MinimalComplexes` 322 lines), Eilenberg–Zilber / Alexander–Whitney shuffle chain equivalences and Leibniz cap-product evaluation against fundamental cycles (`CapProductValue` 1,219 lines, `ShuffleComparison` 828 lines, `EilenbergZilber` 781 lines, `AlexanderWhitney` 640 lines, `SortingHomotopy` 582 lines), Shapiro's lemma (`ShapiroLemma` 888 lines), and arithmetic group-cohomology finiteness (`SmoothComplex` 1,030 lines, `ArithmeticFiniteness` 452 lines).

**Main objects.**
- `ArtinGalois.Fam.Core` (`ArtinConjecture.GaloisFields.Statements.FiniteModel.LimitIsomorphism:37`): for any complete subring $A \subseteq \overline{\mathbb{Q}}_p$ filtered by open ideals $I_m = \{a \in A : \|a\| \le \|p\|^m\}$ with finite quotients $A/I_m$ and two bounded complexes of finite free $A$-matrices $(d_Y, t_Y)$ and $(d_Z, u_Z, n_Z, t_Z)$, if for every $m$ there is a mod-$I_m$ chain map $F_m$ inducing an injection on cohomology onto the intersection of the Fitting invertible part of $u_Z$ and Fitting nilpotent part of $n_Z$ and intertwining $t_Y, t_Z$ up to chain homotopy, then these lift to an $A$-matrix chain map $G$ identifying $H^i(Y \otimes \overline{\mathbb{Q}}_p)$ with the ordinary/slope-zero intersection $(\bigcap_j \mathrm{unitPart}(u_{Z,j})) \cap (\bigcap_k \mathrm{nilPart}(n_{Z,k}))$ Hecke-equivariantly. *Comparison:* Hida's ordinary projector $e = \lim U_p^{n!}$ lifted to bounded complexes of finite free modules over profinite local subrings of $\overline{\mathbb{Q}}_p$ via Mittag-Leffler compactness of finite quotients $A/I_m$.
- `ArtinGalois.HeckeEigenStandardLevel.CapFundamentalChainValueOfLeibniz` (`...Statements.CocycleOperator.Eigenvalue:62`): equates the pairing $\xi(\mathfrak{f}(X.U) \frown_c \eta)$ of a cohomological functional $\xi$ on a cap product against the fundamental chain $\mathfrak{f}(X.U)$ with the signed global zeta integral $\pm X.\mathrm{ZetaIntegral}(D, \varphi, \eta', \vartheta, 0)$ via Poincaré duality and Eilenberg–Zilber shuffle compatibility. *Comparison:* Ash–Ginzburg / Sczech cohomological unfolding of period/zeta integrals via cap product with the fundamental cycle.

**Main theorems.**
- `ArtinGalois.Fam.core_holds : Fam.Core` (`ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentComplexes.Main:4`), `valJ_holds : CapFundamentalChainValueOfLeibniz` (`...CapProductValue.Main:62`), and `ShapiroLemma.Main`.

**Links.**
- *Imports out (edges):* `Mathlib` (47), `T098 GaloisFields.Statements` (42), `T022 GaloisFields.Families` (10), `T103 SolubleLayers.ZetaCocycles` (5), `T066`, `T024` (3 each), `T152`, `T016` (2 each).
- *Imported by (edges):* `T022 GaloisFields.Families` (27), `T137 GaloisFields.Topology` (16), `T290 GaloisFields.Assembly` (10), `T016 SolubleLayers.LinearMethod` (9), `T024` (4), `T101` (2).
- *Declaration reach:* 1,157 / 1,384 declarations reached from Exit EF (`142 / 151` modules).

**Results fed.** Supplies `Fam.Core` to `T022` and `CapFundamentalChainValueOfLeibniz` to `T137`/`T290`/`T016` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T205 `ArtinConjecture.GaloisFields.Adeles` (152 files, 15,253 lines, 1,420 declarations)

**What it builds.** Adelic measure, integration, unipotent radical unfolding, additive character, and Hecke-character density/extension/approximation infrastructure for $\mathrm{GL}_n(\mathbb{A}_F)$ (`UnipotentDecomposition` 2,137 lines, `IntegrandMajorant` 1,641 lines, `AdditiveCharacter` 1,348 lines, `IntegralFactorisation` 1,337 lines, `HeckeCharacterDensity` 856 lines, `UnipotentStabilizer` 815 lines, `HaarFactorization` 719 lines, `HeckeCharacterApproximation` 646 lines, `Conjugation` 591 lines, `VolumeGrowth` 458 lines, `HeckeCharacterExtension` 316 lines).

**Main objects.**
- `ArtinGalois.HeckeCharacterApproximation.HeckeCharApproxPrescribedComponents` (`ArtinConjecture.GaloisFields.Statements.BaseChange.HeckeApproximation:9`): given local Langlands data and a number field $F$, for every finite set $T$ of finite places with prescribed continuous unitary local characters $\xi_u : F_u^\times \to S^1$, prescribed archimedean signs $e_w \in \mathrm{Bool}$ at real places, integer weights $k_w \in \mathbb{Z}$ at complex places, real shifts $t_w \in \mathbb{R}$, and tolerance $\delta > 0$, there exists a global $\mathrm{GL}_1$ form (idele class character) $\chi$ matching $(e_w, k_w)$, approximating $t_w$ within $\delta$ at all infinite places, and matching $\xi_u$ up to an unramified twist $z^{-\deg(w)}$ with $|z|=1, |z-1| < \delta$ at every $u \in T$. *Comparison:* simultaneous local-at-$T$ and archimedean-infinity-type density of global Hecke characters on $\mathbb{A}_F^\times / F^\times$ (Grunwald–Wang + Dirichlet unit-lattice density).

**Main theorems.**
- `approx : Main → HeckeCharApproxPrescribedComponents` (`ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.Main:12`), `ArtinGalois.LocalGlobalisation.heckeExtensionOfLocalLanglands_holds` (`...HeckeCharacterExtension.LocalCharacter:7`), and `factorisation_of_general_factorisation` (`...IntegralFactorisation.Statement:12`).

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (64), `Mathlib` (22), `T024 GaloisFields.AutomorphicForms` (15), `T001 Functoriality.SmallRank.AutomorphicForms` (13), `T048` (11), `T116`, `T023` (5 each), `T022` (3).
- *Imported by (edges):* `T024 GaloisFields.AutomorphicForms` (49), `T087 SolubleLayers.AutomorphicForms` (33), `T059 GaloisFields.TraceFormula` (26), `T133 GaloisFields.ClassFieldTheory` (13), `T016`, `T290` (12 each).
- *Declaration reach:* 892 / 1,420 declarations reached from Exit EF (`121 / 152` modules).

**Results fed.** Supplies global Hecke-character approximation and adelic Haar/Euler integral factorization to `T024`, `T059`, `T087`, `T133`, `T290`, and `T016` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T216 `ArtinConjecture.GaloisFields.GaloisCohomology` (135 files, 14,217 lines, 1,061 declarations)

**What it builds.** Proves a Hensel/Newton inductive Galois-representation lifting theorem modulo powers of $p$-adic ideals using tame Taylor–Wiles projectors (`InductiveLift` 2,350 lines, `LevelCocycles` 1,902 lines, `SmallExtensionLift` 1,264 lines, `CocycleApproximation` 809 lines, `Obstruction` 768 lines, `Obstructions` 115 lines), together with Poitou–Tate tame duality, dual-Selmer bounds, Selmer vanishing after scalar extension, and the $H^2$ Hasse principle for number fields (`PoitouTateTame` 1,687 lines, `SelmerVanishing` 1,543 lines, `DualSelmerBound` 1,096 lines, `SelmerCount` 695 lines, `HassePrincipleH2` 596 lines, `HassePrinciple` 397 lines).

**Main objects.**
- `ArtinGalois.Newton.FrobeniusTameData` and `NewtonLiftingData` (`ArtinConjecture.GaloisFields.GaloisCohomology.Obstructions.NewtonMethod:36`, `...InductiveLift.Main:10`): auxiliary prime tuples $(P_i, \varphi_i, \tau_i)_{i \in \iota}$ of maximal ideals of $\overline{\mathbb{Z}}$ with Frobenius and tame-inertia lifts used to kill $H^2(G_{F,S}, \mathrm{ad}\,\rho)$ obstructions with bounded valuation loss $2\nu$ at each Newton step $i \mapsto i+1$. *Comparison:* Khare–Wintenberger / Ramakrishna / Newton-method Galois lifting modulo $\mathfrak{a}_{i+1}$ with loss $2\nu$.

**Main theorems.**
- `top_case` and `iterationStepImplication_holds : IterationStepImplication` (`ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.Main:10, 29`): lifts a tame-projector representation $\rho$ modulo $\mathrm{pa}_p(i, \mathfrak{a})$ to $\rho'$ modulo $\mathrm{pa}_p(i+1, \mathfrak{a})$ agreeing with $\rho$ modulo $\mathrm{pa}_p(i - 2\nu, \mathfrak{a})$.
- `SelmerVanishing.Main.main` (`...SelmerVanishing.Main:46`) and `DualSelmerBound.Main`: prove dual Selmer annihilation from crystalline local conditions `Sel.R0Crys`.

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (39), `T063 GaloisFields.GaloisRepresentations` (20), `Mathlib` (11), `T146 SolubleLayers.SelmerGroups` (11), `T007` (7), `T207` (3), `T119`, `T121` (2 each).
- *Imported by (edges):* `T016 SolubleLayers.LinearMethod` (18), `T063 GaloisFields.GaloisRepresentations` (6), `T290 GaloisFields.Assembly` (5), `T052 AllFieldsProofs.EveryField` (4), `T024` (4), `T098` (3).
- *Declaration reach:* 1,003 / 1,061 declarations reached from Exit EF (`133 / 135` modules).

**Results fed.** Supplies Newton/Ramakrishna Galois lifting and dual Selmer vanishing to `T063`, `T290`, `T016`, and `T052` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T236 `ArtinConjecture.GaloisFields.NumberFields` (146 files, 12,777 lines, 782 declarations)

**What it builds.** Constructs auxiliary prosoluble, dihedral, totally real, and large number-field extensions with prescribed local splitting, decomposition-group surjectivity, and prime norm counts (`ProsolubleField` 2,260 lines, `DihedralField` 2,089 lines, `AuxiliaryData` 1,812 lines, `LargeField` 1,335 lines, `TotallyRealTower` 1,146 lines, `PrescribedSplitting` 542 lines, `SolvableLayers` 501 lines, `DecompositionGroups` 469 lines, `GaloisTowers` 460 lines, `FieldChains` 447 lines, `MarkedLimitPrimes` 402 lines, `SolvableGlobalization` 379 lines).

**Main objects.**
- `ArtinGalois.BNodes13.DihedralClassExists` (`ArtinConjecture.GaloisFields.Statements.GlobalData.Existence:13`): given global-to-local $H^1$ surjectivity (`BNodes7.H1SurjectsOntoLocalClasses`) and Chebotarev density, constructs for every prime $p$ and initial data tuple $(d_1,\dots,d_5)$ the dihedral-extension global datum `Nonempty (I6 d5)` entering `ArtinSoluble.Main.Data` (`T334`). *Comparison:* Chebotarev + Shafarevich/Kummer construction of dihedral and solvable globalizing extensions with prescribed local behavior at $p$ and auxiliary primes.

**Main theorems.**
- `omega2_holds : BNodes5.Omega2` (`ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.Main:7`), `ArtinGalois.BNodes13.dihedralClassExists_holds : DihedralClassExists` (`...DihedralField.Existence:6`), `BNodes15.i6LinEx_holds : I6LinEx` (`...DihedralField.LinearExistence:5`), `BNodes6.i9Onto_holds` (`...LargeField.RestrictionSurjective:70`), and `PW.placeNormCount_holds` (`...Places.NormCount:93`).

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (55), `T063 GaloisFields.GaloisRepresentations` (9), `T207 Functoriality.SmallRank.NumberFields` (8), `Mathlib` (7), `T146` (7), `T133` (7), `T007` (6), `T132` (6).
- *Imported by (edges):* `T016 SolubleLayers.LinearMethod` (19), `T063 GaloisFields.GaloisRepresentations` (18), `T022 GaloisFields.Families` (16), `T024 GaloisFields.AutomorphicForms` (11), `T290 GaloisFields.Assembly` (10), `T023 GaloisFields.LFunctions` (9).
- *Declaration reach:* 679 / 782 declarations reached from Exit EF (`127 / 146` modules).

**Results fed.** Supplies the dihedral/prosoluble global field-datum steps `I1..I9` (`BNodes*`) to `T290`, `T334`, and `T016` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T274 `ArtinConjecture.GaloisFields.LocalFields` (122 files, 10,280 lines, 669 declarations)

**What it builds.** Local Weil and Weil–Deligne representation theory over non-archimedean local fields: finiteness of open subgroups of bounded index in the local Weil group $W_K$ and finiteness of irreducible Weil–Deligne representations of bounded rank and conductor up to unramified twist (`WeilGroupOpenSubgroups` 1,121 lines, `CharacterFiniteness` 389 lines, `BoundedParameters` 186 lines, `BoundedDegreeExtensions` 149 lines), conductor behavior under local induction (`InducedConductors` 710 lines, `WeilDeligneConductors` 365 lines), Krasner globalization of local extensions (`KrasnerGlobalization` 414 lines), and $p$-adic coefficient rings (`CoefficientRings` 596 lines, `TeichmullerExpansion` 176 lines).

**Main objects.**
- `ArtinGalois.WeilRepBoundedConductorFiniteness.FinSub`, `FinCond`, and `NFinSub` (`ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness:11, 14, 16`): `FinSub` states that for every local field datum $x : \mathrm{LF}$ and bound $J \in \mathbb{N}$, $x.W$ has only finitely many open subgroups $H$ with $0 < [x.W : H] \le J$, each realized as the image of $y.W \hookrightarrow x.W$ for a finite extension $e : \mathrm{Ext}\,x\,y$ of degree $[x.W : H]$; `FinCond` is the resulting finiteness of irreducible Weil–Deligne representations of rank $\le n$ and conductor $\le c$ modulo unramified twist; `NFinSub` is `LLC → Lent2 → FinSub`. *Comparison:* Krasner's lemma finiteness of extensions of bounded degree of a $p$-adic local field together with Koch/Deligne finiteness of local Galois/Weil–Deligne types of bounded conductor.
- `ArtinGalois.StepConductorPieces.ConductorInduction` (`...Statements.RamifiedPlaces.StepConductor:20`): for a local field extension $w \mid v$ of number fields $K/F$ and induced Weil–Deligne parameters $V = \operatorname{Ind}_{W_{K_w}}^{W_{F_v}} V'$, bounds $|a(\varepsilon, V) - f(w/v) a(\varepsilon, V')| \le c$ with $c$ depending only on $(w/v, \dim V', \dim V)$ (the discriminant term $v(\mathfrak{d}_{K_w/F_v}) \dim V'$). *Comparison:* classical Artin-conductor induction formula $f(\operatorname{Ind} V') = f(w/v) f(V') + v(\mathfrak{d}_{K_w/F_v}) \dim V'$.

**Main theorems.**
- `ArtinGalois.WeilRepBoundedConductorFiniteness.nFinSub_holds : NFinSub` (`ArtinConjecture.GaloisFields.LocalFields.WeilGroupOpenSubgroups.Main:33`), `StepConductorPieces.induced_conductor_bound : ConductorInduction` (`...WeilDeligneConductors.InducedConductorBound:77`), `Fam.coefficientRingProperties_holds` (`...CoefficientRings.Main:11`), and `KrasnerGlobalization.Main`.

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (38), `T063 GaloisFields.GaloisRepresentations` (20), `Mathlib` (18), `T078 GaloisFields.PadicGroups` (13), `T023` (9), `T135` (9), `T035` (8), `T015` (7).
- *Imported by (edges):* `T022 GaloisFields.Families` (72), `T063 GaloisFields.GaloisRepresentations` (37), `T023 GaloisFields.LFunctions` (22), `T024 GaloisFields.AutomorphicForms` (21), `T290 GaloisFields.Assembly` (17), `T087` (16).
- *Declaration reach:* 376 / 669 declarations reached from Exit EF (`66 / 122` modules).

**Results fed.** Supplies bounded-conductor Weil–Deligne finiteness, Krasner globalization, and induced conductor bounds to `T022`, `T063`, `T023`, `T024`, and `T290` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T398 `ArtinConjecture.GaloisFields.MeasureTheory` (35 files, 3,569 lines, 200 declarations)

**What it builds.** Proves Weil's quotient Haar integration cutoff formula (`WeilIntegration` 330 lines), shear invariance of global Whittaker product measures (`ProductMeasures` 259 lines, `HaarCoordinates` 283 lines, `HaarMeasure` 142 lines), slab unfolding on fundamental domains (`FundamentalDomains` 217 lines), and convergence of finite and infinite Euler-product probability means (`EulerProductMean` 898 lines, `FiniteProductMean` 802 lines, `LocalMean` 300 lines).

**Main objects.**
- `ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilFormulaCutoffClaim` and `FixIso` (`ArtinConjecture.GaloisFields.Statements.AdelicMeasures.WeilFormulaCutoff:12, 24`): `WeilCut` relates $\int_G f(g)\,d\mu(g)$ to $\int_G \beta(g) \int_H f(hg)\,d\nu(h)\,d\mu(g)$ against a cutoff Bruhat function $\beta$, and `FixIso` embeds $\mathrm{GL}_N(\mathbb{A}_{k^+})$ as the closed fixed subgroup $\{x : \bar{x} = x\} \le \mathrm{GL}_N(\mathbb{A}_k)$. *Comparison:* Weil's quotient integration formula with smooth cutoff on $\mathrm{GL}_N(\mathbb{A}_k)$.

**Main theorems.**
- `ArtinGalois.AutomorphicHeckeAnalysis.Wl.xWeil_holds : WeilFormulaCutoffClaim` (`ArtinConjecture.GaloisFields.MeasureTheory.WeilIntegration.Main:5`), `Lf.j2_holds` (`...FiniteProductMean.Main:4`), `L6.j_holds` (`...EulerProductMean.Main:6`), and `GlobalWhittakerIntegral.shearI_holds` (`...ProductMeasures.ShearInvariance:154`).

**Links.**
- *Imports out (edges):* `Mathlib` (20), `T098 GaloisFields.Statements` (14), `T048 ForMathlib` (7), `T059` (4), `T023` (3), `T205` (2), `T024`, `T078` (1 each).
- *Imported by (edges):* `T137 GaloisFields.Topology` (8), `T016 SolubleLayers.LinearMethod` (7), `T059 GaloisFields.TraceFormula` (5), `T024 GaloisFields.AutomorphicForms` (5), `T087` (3), `T199` (2).
- *Declaration reach:* 159 / 200 declarations reached from Exit EF (`28 / 35` modules).

**Results fed.** Supplies Weil quotient integration and Euler-product measure means to `T059`, `T024`, `T137`, and `T016` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T413 `ArtinConjecture.GaloisFields.Lattices` (27 files, 3,114 lines, 226 declarations)

**What it builds.** Proves Mahler's compactness criterion and compact truncation away from short lattice vectors on $\mathrm{GL}_N(\mathbb{A}_K)$ Hermitian cones (`MahlerCriterion` 927 lines, `ShortVectors` 654 lines, `ShortRegion` 461 lines), Hadamard short-vector inequalities over general number fields, Iwasawa/Hermite triangular lattice reduction (`BumpFunction` 706 lines), and integral Weyl-module coefficient lattices (`CoefficientLattices` 366 lines).

**Main objects.**
- `ArtinGalois.FundamentalChainSplit.TruncCpt` (`ArtinConjecture.GaloisFields.Statements.FundamentalChain.TriangulationAndUnfolding:43`): for any standard locally symmetric setup $X : \mathrm{Setup}\,K\,N$ over a number field $K$ and threshold $c > 0$, there exist a compact subset $C \subseteq X.\mathrm{cone}$ and a finite set $A \subset \mathrm{GL}_N(\mathbb{A}_K^\infty)$ of double-coset representatives such that every point $z \in X.Z$ in the determinant-scale slab $1 \le X.m(z) \le e$ having no nonzero lattice vector of scale-free length $< c$ (`¬ X.Short c z`) is $\mathrm{GL}_N(K)$-conjugate into $C \times (A \cdot X.U / X.U)$. *Comparison:* Mahler's compactness criterion on the space of $\mathcal{O}_K$-lattices $\mathrm{GL}_N(K) \backslash \mathrm{GL}_N(\mathbb{A}_K)^1 / K_\infty X.U$.

**Main theorems.**
- `ArtinGalois.FundamentalChainSplit.truncCpt_holds : TruncCpt` (`ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.CompactTruncation:74`), `ConeIntegralRelativeDegree.bumpEx_holds : BumpEx` (`...BumpFunction.Main:8`), and `hadamardShortLatticeVectorsAtPoint_holds` (`...ShortVectors.HadamardGeneralField:8`).

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (16), `T048 ForMathlib` (6), `T024` (4), `T022` (3), `T205`, `T116`, `T290` (1 each).
- *Imported by (edges):* `T137 GaloisFields.Topology` (17), `T199 GaloisFields.RepresentationTheory` (9), `T152 GaloisFields.Analysis` (4), `T290` (3), `T016`, `T087` (2 each).
- *Declaration reach:* 192 / 226 declarations reached from Exit EF (`22 / 27` modules).

**Results fed.** Supplies Mahler compactness truncation of the thick part of $\mathrm{GL}_N$ locally symmetric spaces to `T137` (`Topology`) and `T290` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T422 `ArtinConjecture.GaloisFields.Parts` (28 files, 2,806 lines, 202 declarations)

**What it builds.** Proves bridge lemmas connecting Hida-family minimal primes, cyclic-descent oldforms, anchor-family existence, and weight-mass domains (`Part01`..`Part07`, `Part01Key`, `AuxiliaryFamily`), discharging `AutomorphicHeckeAnalysis.Kd.J`, `Fam.DescentMinimalPrime.{OldPointSimpleIntegral, SimplePointsFormNeighbourhood}`, and `Fam.CyclicDescentOldform.N_join`.

**Main objects.**
- `ArtinGalois.AutomorphicHeckeAnalysis.Fz.Dom` (`ArtinConjecture.GaloisFields.Parts.Part07:12`): packages `PW.WeightMassData T Tw` for a twist datum $T$ and prime-rank CM tower `Tw : Tower2 k`. *Comparison:* internal Stage 1 parameter bundle between spectral mass bounds and family counts.

**Main theorems.**
- `ArtinGalois.AutomorphicHeckeAnalysis.Kd.j_holds` (`...Parts.Part01Key:3`), `Fam.DescentMinimalPrime.oldPointSimpleIntegral_holds` and `pOpen_holds` (`...Part05:7, 13`, openness of the simple-eigenvalue locus around an old point on a Hida family), and `Fam.CyclicDescentOldform.n_join_holds` (`...Part01:4`).

**Links.**
- *Imports out (edges):* `T022 GaloisFields.Families` (24), `T098 GaloisFields.Statements` (11), `T024`, `T048` (4 each), `T101`, `Mathlib` (2 each), `T023`, `T290` (1 each).
- *Imported by (edges):* `T022 GaloisFields.Families` (22), `T059 GaloisFields.TraceFormula` (9), `T024 GaloisFields.AutomorphicForms` (6), `T016`, `T224` (3 each), `T087` (2).
- *Declaration reach:* 134 / 202 declarations reached from Exit EF (`20 / 28` modules).

**Results fed.** Supplies Hida oldform/simple-point neighborhood lemmas to `T022` and `T059` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T456 `ArtinConjecture.GaloisFields.LinearAlgebra` (14 files, 1,832 lines, 128 declarations)

**What it builds.** Classifies relevant unipotent-orbital $\sigma$-symmetric matrices (`RelevantOrbitClassification`) in odd rank $N$ for the Flicker–Rallis / Jacquet–Ye relative trace formula (`TwistedConjugacyOrbits` 936 lines), proves linear invariance of global Whittaker matrix-multiplication integrals and Lie-algebra alternating minor expansions (`Minors` 546 lines), and constructs orthogonal-complement Hermitian projections (`HermitianForms` 350 lines).

**Main objects.**
- `ArtinGalois.KA.RelevantOrbitClassification` (`ArtinConjecture.GaloisFields.Statements.SymmetricSpaceMinors.QuadraticConjugation:35`): for any quadratic extension $k/F$ of characteristic $\neq 2$ with involution $c : \mathrm{Conj}\,F\,k$ and odd $N$, every matrix $s \in \mathrm{Matrix}(\mathrm{Fin}\,N, \mathrm{Fin}\,N, k)$ in the symmetric space (`InSymmetricSpace c s`) whose unipotent double-coset Whittaker orbital character does not vanish identically (`IsRelevantOrbit c s`) admits an upper-unitriangular $u$ ($v = u^{-1}$) and norm-one $z \in k^1$ ($z \cdot c.\sigma(z) = 1$) such that either $v s \bar{u} = z I_N$ or $v s \bar{u} = z \cdot \mathrm{sCirc}(c, N, r, a)$ for some $1 \le r$ with $2r < N$ and $a \in \mathrm{GL}_r(k)$. *Comparison:* Jacquet–Ye / Flicker Bruhat-cell classification of relevant double cosets $N \backslash S_N(k) / N$ (generalized Kloosterman orbital representatives) in odd rank $N$.

**Main theorems.**
- `ArtinGalois.KA.relevantOrbitClassification_holds : RelevantOrbitClassification` (`ArtinConjecture.GaloisFields.LinearAlgebra.TwistedConjugacyOrbits.Main:92`) and `GlobalWhittakerIntegral.linI_holds : AdelicIntegralLinearInvariance₂` (`...Minors.MatrixMultiplicationMap:111`).

**Links.**
- *Imports out (edges):* `Mathlib` (5), `T048 ForMathlib` (3), `T098 GaloisFields.Statements` (3), `T137`, `T413`, `T024` (1 each).
- *Imported by (edges):* `T024 GaloisFields.AutomorphicForms` (3), `T137 GaloisFields.Topology` (2), `T152`, `T101`, `T398`, `T059` (1 each).
- *Declaration reach:* 90 / 128 declarations reached from Exit EF (`8 / 14` modules).

**Results fed.** Supplies the odd-rank relevant Bruhat-orbit classification to the relative trace formula (`T059`) and `T024` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T472 `ArtinConjecture.GaloisFields.RigidGeometry` (18 files, 1,413 lines, 108 declarations)

**What it builds.** Constructs the sequence of $p$-adic concentric affinoid/integral polydisc subrings $A_t$ (`IsPt E d t A ι`, corresponding to $|X_i|^t \le |p|$ inside $\mathcal{O}_E[[X_1,\dots,X_d]]$) and proves that a monic polynomial $\Phi \in A_0[Y]$ irreducible over $\mathrm{Frac}(A_0)$ remains irreducible over $\mathrm{Frac}(A_t)$ for all sufficiently small radii $t \ge t_0$ (`PolydiscRing` 1,413 lines).

**Main objects.**
- `ArtinGalois.DeformationLinkStatements.PtRing` and `PtIrr` (`ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements:52, 64`): `PtRing` asserts the existence for every $t \in \mathbb{N}$ of a ring $A_t$ realizing $\mathcal{O}_E[[X_1,\dots,X_d]][X_i^t/p]\hat{\phantom{x}}$ with flat generic fiber $A_0 \to A_t[1/p]$ capturing all $\mathcal{O}_E$-points of the open disc $|x_i|^t < |p|$; `PtIrr` asserts that any monic polynomial $\Phi \in A_0[Y]$ irreducible over $\mathrm{Frac}(A_0)$ stays irreducible over $\mathrm{Frac}(A_t)$ for all $t \ge t_0$. *Comparison:* de Jong / Conrad rigid-analytic irreducible-component germ persistence as an open formal polydisc shrinks to $0$ (proved algebraically via Gauss's lemma and integral closure of $\mathcal{O}_E$-polydisc rings without general rigid geometry).

**Main theorems.**
- `ArtinGalois.DeformationLinkStatements.ptRing_holds : PtRing` (`ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.Main:4`) and `ptIrr_holds : PtIrr` (`...PolydiscRing.Irreducibility:6`).

**Links.**
- *Imports out (edges):* `T098 GaloisFields.Statements` (3), `T007 Functoriality.SmallRank.GaloisRepresentations` (2), `T048`, `T221`, `T192` (1 each).
- *Imported by (edges):* `T016 SolubleLayers.LinearMethod` (2), `T063 GaloisFields.GaloisRepresentations` (1).
- *Declaration reach:* 105 / 108 declarations reached from Exit EF (`18 / 18` modules).

**Results fed.** Supplies small-polydisc irreducibility persistence to `T063` and `T016` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T546 `ArtinConjecture.GaloisFields.GroupTheory` (5 files, 322 lines, 11 declarations)

**What it builds.** Proves Camille Jordan's theorem (1878) on finite complex linear groups (`JordanTheorem` 322 lines): for every dimension $n \in \mathbb{N}$ there exists an explicit index bound $J(n) \in \mathbb{N}$ such that every finite subgroup $G \le \mathrm{GL}_n(\mathbb{C})$ contains an abelian subgroup $A \le G$ of index $[G : A] \le J(n)$.

**Main objects.**
- `ArtinGalois.WeilRepBoundedConductorFiniteness.Jordan` (`ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness:9`):
  $$\forall\, n \in \mathbb{N},\; \exists\, J \in \mathbb{N},\; \forall\, G \le \mathrm{GL}_n(\mathbb{C}),\; \mathrm{Finite}(G) \Longrightarrow \exists\, A \le G,\; (\forall a, b \in A,\, ab = ba) \;\wedge\; [G : A] \le J.$$
  *Comparison:* exact classical Jordan theorem on finite subgroups of $\mathrm{GL}_n(\mathbb{C})$ (with $A$ abelian; normality of $A$ is not needed for the conductor-finiteness reduction and is omitted from the predicate, though passing to the core or commutator ball yields a bounded-index subgroup).

**Main theorems.**
- `ArtinGalois.WeilRepBoundedConductorFiniteness.jordan_holds : Jordan` (`ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.Main:7`), proved via unitary averaging (`UnitaryInvariantHermitian`), commutator Frobenius-norm contraction near $I_n$, and net covering on compact $\mathrm{U}(n)$.

**Links.**
- *Imports out (edges):* `Mathlib` (6), `T098 GaloisFields.Statements` (1).
- *Imported by (edges):* `T023 GaloisFields.LFunctions` (1, for bounded-conductor local Weil–Deligne type finiteness).
- *Declaration reach:* 11 / 11 declarations reached from Exit EF (`5 / 5` modules).

**Results fed.** Supplies Jordan's theorem to `FinCond` in `T023` (`GaloisFields.LFunctions`) $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

### 4.4 `ArtinConjecture.AllFieldsProofs` (36 topics, 4,070 files, 496,409 lines)

`AllFieldsProofs` (namespaces `ArtinAllFieldsProofs`, `ArtinAllFieldsLemmas`, `ThetaMeasures`, and `KappaUniqueness`) holds the technical proof packages imported by `AllFields` (`Stage 3`). Each topic mirrors a subsystem of `AllFields` or supplies local/cohomological lemmas for `EveryField` (`T011`): proofs for `EveryField` strata, arcs, Newton steps, and full-level lifting (`T052`), rank induction and two-flag loci (`T076`), crystalline lifting paths (`T109`), block-cut homology models and polar measure relations (`T120`), cyclic tower existence and Dold–Kan Lefschetz trace identities (`T124`), Katz $p$-adic measures (`T130`), Galois-point torus minors and arrow symmetry (`T157`), potential diagonalizability over $A_{\mathrm{inf}}$ (`T160`), $p$-adic analytic pairings and Koszul permutations (`T166`), adelic residual eigenforms and unitary weak approximation (`T170`), $\kappa$-uniqueness and Fourier Riemann sums (`T185`), arithmetic compact-induction homology finiteness (`T195`), and 24 focused supporting topics (`T264`–`T589`).

#### T052 `ArtinConjecture.AllFieldsProofs.EveryField` (785 files, 97,053 lines, 5,858 declarations)

**What it builds.** Proof engine directly backing `T011` (`AllFields.EveryField`, 674 outgoing and 137 incoming import edges): proves automorphy propagation along analytic arcs (`Automorphy` 9,065 lines, `ArcExistence` 5,025 lines, `SeriesAlongArc` 1,897 lines, `AnnulusArgument` 2,726 lines, `ContinuationAlongMaps` 969 lines), $p$-power annihilation of mod-$p$ block strata (`BlockStrata` 8,093 lines, `ThinOperatorCompression` 8,84 lines), wild twist derivatives and twisted vanishing orders at $p$ (`TwistDerivativesAtP` 5,415 lines, `TwistedOrder` 4,566 lines, `SmoothnessAtP` 1,702 lines), full-level Newton lifting and stage Koszul regularity (`FullLevelLiftingStep` 4,834 lines, `StageKoszulMaps` 3,576 lines, `RetractionNonvanishing` 2,846 lines, `ApproximateLifting` 2,549 lines, `FullLevels` 2,194 lines, `KoszulRegularity` 1,720 lines, `NewtonLemma` 1,430 lines, `NewtonLevel` 1,123 lines, `NewtonStep` 936 lines), and Iwahori principal-series kernel injectivity (`PrincipalSeriesKernel` 1,531 lines, `PrincipalSeriesSurjectivity` 1,280 lines).

**Main objects.**
- `ArtinAllFieldsProofs.PrincipalSeriesInjectivity.Meets` and `ChartLocalHeckeOperators.IsChart` (`ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesKernel.LocalKernel:28`, `...PrincipalSeriesRelations.CosetProducts:136`): double-coset intersection relation between $\mathrm{GL}_\iota(F)$ elements and maximal-compact / Iwahori-with-$U$ cosets, and local diamond-unit chart subgroups `diamondUnitSubgroup p g j` satisfying `Loc.IsTame`. *Comparison:* local Iwahori–Bruhat coset separation for principal-series test vectors at auxiliary Taylor–Wiles/diamond places.

**Main theorems.**
- `kills_key` (`ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.SingleStratumKey:10`): for a block datum $B : \mathrm{Blk}\,N\,M\,K$ supported on wild places $B.V \subseteq \mathrm{wild}_p(K)$, compact-open subgroups $J, J_0$ at $B.V$, and ramification-size bound $s$, produces uniform exponents $n > 0$ and $e \in \mathbb{N}$ killing single-stratum mod-$p$ boundary subquotients across all levels $S$ with $|S| \le s$.
- `exists_common_visible_extension_sup` and `persist` (`...TwistedOrder.Main:29, 32`): constructs common visible deep level extensions $T_1$ dominating pairs of deep levels $S_1, S_2$ and proves persistence of twisted vanishing-order bounds along strictly antitone weight tuples.
- `PrincipalSeriesInjectivity.key` (`...PrincipalSeriesKernel.LocalKernel:28`): for tame $U \le F^\times$ and $r, r' \in K_{\max}$, if $g$ meets $r \cdot \mathrm{Iw}(U)$ and $g\,\mathrm{diag}(t)$ meets $r' \cdot \mathrm{Iw}(U)$, then $r^{-1} r' \in \mathrm{Iw}(\mathcal{O}_F^\times)$ and ($r = r' \Rightarrow \forall i,\, t_i \in U$).

**Links.**
- *Imports out (edges):* `T011 AllFields.EveryField` (674), `Mathlib` (61), `T081 AllFields.Complexes` (46), `T016 SolubleLayers.LinearMethod` (35), `T146 SolubleLayers.SelmerGroups` (32), `T193 AllFields.GaloisPoints` (30), `T048` (22), `T195` (18).
- *Imported by (edges):* `T011 AllFields.EveryField` (137), `T589 AllFieldsProofs.Assembly` (54), `T195` (4), `T281` (2), `T076` (1).
- *Declaration reach:* 5,131 / 5,858 declarations reached from Exit EF (`703 / 780` modules).

**Results fed.** Largest proof package of `AllFieldsProofs`, imported directly across 137 edges by `T011` (`EveryField`) and 54 edges by `T589` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T120 `ArtinConjecture.AllFieldsProofs.BlockStep` (186 files, 32,654 lines, 2,187 declarations)

**What it builds.** Proves the homological and measure-relation lemmas underlying the $(n \to n+1)$ block-cut step `BlockStep₂.Step.drops` in `T011` (`BlockStep.Statement:22` directly invokes `PolarMeasureRelations.{integ_relation_of_const_relation, trunc_id, drops_core}` from this topic): constructs stage homology models (`HomologyModel` 4,292 lines, `BasicTestFiniteness` 2,076 lines, `FiniteSlope` 1,726 lines), block-cut cap-product surjectivity (`BlockCut` 5,951 lines, `BlockCutUnitCase` 752 lines, `BlockDescent` 2,806 lines), simple-zero and pole-absence divisibility (`SimpleZeros` 3,170 lines, `NoPole` 2,146 lines), and ultraproduct stage-ring limits (`LimitLaws` 1,441 lines, `EndOfStep` 1,214 lines, `DiscreteValuationExtension` 959 lines, `StageGroupRings` 853 lines, `LimitCore` 811 lines).

**Main objects.**
- `ArtinAllFieldsProofs.StageRingChange.blk` (`ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Defs:18`) and `MeasureFamilyLimit.Near` (`...LetterLimits.OperatorLimit:38`): degree-block projection endomorphisms on finite free stage modules `Fin h → A` and ultrafilter proximity equivalence on two-index stage module families `∀ i : StageIndex₂, M i`. *Comparison:* stage-level finite free homology model approximating the patched block-step complex.

**Main theorems.**
- `exists_rep` (`ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Existence:13`): for $n \neq 0$, characteristic-$p$ residue field $k$, and numbered stage datum $y$ with nonvanishing discriminant image $f'(\mathfrak{r}'.x(y.\mathrm{disc})) \neq 0$, constructs a finite rank $h$, zeta operators $Z : \mathrm{ZetaOperators}\,h\,F\,\mathfrak{r}'.\Lambda$, and nonvanishing scalar $c$ realizing `IsRepSt C f' 𝔫 y Z c`.
- `surj_z_cap` (`...BlockCut.Surjectivity:45`) and `PolarMeasureRelations.{integ_relation_of_const_relation, trunc_id, drops_core}`: prove cap-product surjectivity onto block-cut cycles modulo boundaries and convert constant-term annihilation of evaluated Katz words into Iwasawa $\xi$-integral relations, contradiction-closing `BlockStep₂.Step.drops`.

**Links.**
- *Imports out (edges):* `T011 AllFields.EveryField` (135), `Mathlib` (35), `T125 AllFields.PatchedComplexes` (20), `T322` (6), `T146` (5), `T221`, `T149` (3 each), `T195` (1).
- *Imported by (edges):* `T011 AllFields.EveryField` (62).
- *Declaration reach:* 1,416 / 2,187 declarations reached from Exit EF (`123 / 186` modules).

**Results fed.** Directly backs `ArtinConjecture.AllFields.EveryField.BlockStep.Statement` in `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T124 `ArtinConjecture.AllFieldsProofs.BaseChange` (169 files, 31,930 lines, 1,900 declarations)

**What it builds.** Proves the supporting theorems for `T149` (`AllFields.BaseChange`, 122 outgoing and 43 incoming edges) and `T096` (`EisensteinDivisor`, 51 outgoing and 37 incoming edges): existence of cyclic $p$-power base-change towers sparing finite sets of plain primes while linking primes with nonvanishing zeta differentials (`TowerExistence` 1,556 lines, `CyclicInduction` 1,351 lines, `CyclicSteps` 916 lines, `TorusLayers` 867 lines, `TowerTransfer` 705 lines, `PrimeDescent` 663 lines), Dold–Kan simplicial-to-chain Lefschetz trace formulas and tensor-power trace congruences (`TensorPowerTrace` 2,562 lines, `LefschetzCongruence` 1,231 lines, `LefschetzFiniteModel` 1,216 lines, `SmithTheory` 1,197 lines, `LefschetzHomotopy` 1,051 lines, `LefschetzFreeComplexes` 972 lines), and Shirshov word/matrix-order bounds (`RepresentationOrder` 1,031 lines, `Shirshov` 672 lines).

**Main objects.**
- `ArtinAllFieldsProofs.MatrixOrderSplitting.ord` (`ArtinConjecture.AllFieldsProofs.BaseChange.RepresentationOrder.Entries:21`): the $R$-subalgebra generated inside $n \times n$ matrices by the image of a group representation $\rho : \Gamma \to M_n(\Omega)$, bounded in finite generation via Shirshov's height theorem. *Comparison:* Shirshov/Procesi trace-and-word generation of matrix group-ring images.

**Main theorems.**
- `main_towers` (`ArtinConjecture.AllFieldsProofs.BaseChange.TowerExistence.Main:15`): for a full level $S$, cyclic $\mathbb{F}_p$-step character $\psi_0 \in S.\mathrm{homs}(\mathbb{Z}/p\mathbb{Z})$, and finite set $\mathcal{N}$ of plain ideals of $S.\Lambda$ containing a subset $\mathcal{L} \subseteq \mathcal{N}$ of linked ideals where `S.zetaDifferential ψ₀ ∉ 𝔭`, constructs a deep enlargement $T \ge S$ and $\mathbb{Z}_p$-lifts $(\psi, \xi)$ (`bar ψ = ψ₀`, `IsTowers T ψ ξ`) sparing every $\mathfrak{p} \in \mathcal{N}$ and tower-linking every $\mathfrak{p} \in \mathcal{L}$.
- `lefschetz_eq_finsum_trace_doldKan` (`...TensorPowerTrace.Main:328`): for any simplicial finite free $W$-module $X$ whose normalized Dold–Kan complex vanishes in degrees $\ge d$ and any endomorphism $\Phi : X \to X$, the Lefschetz number of $\Phi$ on the alternating face-map complex equals $\sum_j (-1)^j \operatorname{Tr}(N(X)_j(\Phi))$.

**Links.**
- *Imports out (edges):* `T149 AllFields.BaseChange` (122), `T449 AllFields.Monodromy` (63), `T096 AllFields.EisensteinDivisor` (51), `Mathlib` (48), `T146` (19), `T221` (18), `T193` (13), `T322` (8).
- *Imported by (edges):* `T149 AllFields.BaseChange` (43), `T096 AllFields.EisensteinDivisor` (37).
- *Declaration reach:* 1,557 / 1,900 declarations reached from Exit EF (`144 / 169` modules).

**Results fed.** Directly backs `T149` (`BaseChange`) and `T096` (`EisensteinDivisor`) $\to$ `T125`/`T335`/`T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T157 `ArtinConjecture.AllFieldsProofs.GaloisPoints` (104 files, 21,358 lines, 1,282 declarations)

**What it builds.** Proves the Jacobian, versality, first-order torus-minor, and Ext-arrow symmetry theorems for reducible/triangular Galois deformation points used by `T193` (`AllFields.GaloisPoints`, 105 outgoing and 60 incoming edges): computes first-order character expansions modulo $t_n^2$ in terms of triple-product cocycles (`TorusLocalMinors` 1,407 lines, `SpotTriples` 1,465 lines, `UnitTriples` 1,043 lines), proves symmetry of off-diagonal Ext/arrow dimensions at deep levels (`ArrowCount` 1,072 lines, `ArrowMatrices` 498 lines), and establishes formal smoothness/versality and triangular word density (`GenericPoints` 1,723 lines, `JacobianCriterion` 1,115 lines, `NormalFaces` 1,096 lines, `TorusPoints` 1,090 lines, `TriangularWordDensity` 852 lines, `Versality` 822 lines).

**Main objects.**
- `ArtinAllFieldsProofs.YArrows2` (`z.arrows i l`) and `YTorus2` (`P.lastTriple S a`) (`ArtinConjecture.AllFieldsProofs.GaloisPoints.ArrowCount.ArrowsAtPoint:177`, `...TorusLocalMinors.FirstOrderTerm:186`): off-diagonal 1-cocycle extension spaces between the $i$-th and $l$-th diagonal characters of a reducible point $z$, and the first-order determinant/torus-minor invariant coupling the $(n+1)$-st block parameter $t_n$ to a unit $a \in S.U$. *Comparison:* Bellaïche–Chenevier reducible pseudorepresentation Ext-graph (`arrows i l`) and triple-product Massey/cup invariant along reducible deformation walls.

**Main theorems.**
- `ArtinAllFieldsProofs.YArrows2.symm` (`...ArrowCount.ArrowsAtPoint:177`): at a deep level $S$, $\dim_{z.k} z.\mathrm{arrows}(i, l) = \dim_{z.k} z.\mathrm{arrows}(l, i)$ for all $i \neq l$ (via global Euler–Poincaré / Poitou–Tate balance).
- `ArtinAllFieldsProofs.YTorus2.last` (`...TorusLocalMinors.FirstOrderTerm:186`): for a local Galois point $P : \mathrm{GPt}\,F\,(n+1)\,A$ mapped to a torus point $x : \mathrm{Pt}\,O\,(S.\mathrm{Tor}(n+2))\,R$ with $f(P.t_j) \in \mathfrak{m}_R$ and $a \in S.U$,
  $$f(P.t_n)^2 \;\Big|\; \bigl(x.\mathrm{chr}(S.\mathrm{emb}_{n+1}(a)) - 1 - f(P.t_n) \cdot (P.\mathrm{map}\,f).\mathrm{lastTriple}(S,a)\bigr).$$

**Links.**
- *Imports out (edges):* `T193 AllFields.GaloisPoints` (105), `T221` (21), `T146` (19), `Mathlib` (15), `T449` (14), `T149` (10), `T048` (5), `T016` (2).
- *Imported by (edges):* `T193 AllFields.GaloisPoints` (60), `T052` (2), `T011` (1).
- *Declaration reach:* 1,174 / 1,282 declarations reached from Exit EF (`101 / 104` modules).

**Results fed.** Directly backs `T193` (`AllFields.GaloisPoints`) $\to$ `T096`/`T076`/`T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T160 `ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability` (178 files, 20,704 lines, 1,311 declarations)

**What it builds.** Proves local potential diagonalizability (in the sense of Barnet-Lamb–Gee–Geraghty–Taylor) and unbroken Breuil–Kisin / $A_{\mathrm{inf}}$-lattice connections for $p$-adic crystalline Galois representations along Kummer and unramified towers (`UnbrokenFamilies` 1,237 lines, `StepDataExistence` 1,145 lines, `ConjugateFamilies` 958 lines, `AuxiliaryFieldConstruction` 865 lines, `KummerTowerLayer` 836 lines, `BreuilKisinFactorisation` 820 lines, `DiagonalEndLift` 810 lines, `PointDatum` 806 lines, `TotallyRamifiedExtension` 678 lines, `UnbrokenNewtonPolygon` 656 lines, `CycleProductMinors` 617 lines, `DeRhamDensity` 606 lines, `FrobeniusConjugateLift` 595 lines, `FrobeniusCycleProduct` 314 lines), supplying `plainPotentiallyDiagonalisable_holds₂` to `Automorphy.Proportion` in `T011`.

**Main objects.**
- `ThetaMeasures.Left.tensorAinfValueAtZero` and `SpecialFibreStepConstruction.componentXiElement` (`ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.ValueAtZeroDefs:9`, `...StepDataExistence.Defs:50`): evaluation endomorphisms and $\xi$-elements in $\mathcal{O}_E \otimes_{\mathbb{Z}_p} A_{\mathrm{inf}}$ (`IntegersTensorAinf E`) controlling Breuil–Kisin-Fargues Frobenius modules across embeddings $\tau \in \mathrm{SgK}(\mathcal{K}, E)$. *Comparison:* Gao–Liu / Emerton–Gee / BLGGT Breuil–Kisin-$A_{\mathrm{inf}}$ family connecting arbitrary crystalline lifts of regular Hodge–Tate weights to diagonal (ordinary) crystalline points over finite extensions of $\mathbb{Q}_p$.

**Main theorems.**
- `FrobeniusCycleProduct.Main.left` (`...FrobeniusCycleProduct.Main:13`) and `KummerTowerLayer.SingleInteger.step` (`...KummerTowerLayer.SingleInteger:15`): construct Kummer-tower extensions $L \le L'$ untilt-realizing tilted uniformizers $x \in \mathrm{Fl}_p$ while preserving non-$p^2$-cyclotomic witnesses, and connect crystalline representations $V : \mathrm{LRep}\,p\,C.N$ over $\mathcal{O}_E \otimes A_{\mathrm{inf}}$ along exact-position Frobenius cycle products to potentially diagonalizable points (feeding `T076` and `T011`).

**Links.**
- *Imports out (edges):* `T054 Functoriality.SmallRank.PadicHodgeTheory` (114), `T076 AllFieldsProofs.RankInduction` (109), `Mathlib` (10), `T016` (6), `T027` (5), `T007`, `T011` (4 each), `T119` (3).
- *Imported by (edges):* `T076 AllFieldsProofs.RankInduction` (96), `T011 AllFields.EveryField` (10).
- *Declaration reach:* 1,270 / 1,311 declarations reached from Exit EF (`178 / 178` modules — 100% module reach).

**Results fed.** Directly feeds `T076` (`RankInduction`) and `T011` (`plainPotentiallyDiagonalisable_holds₂` in `Automorphy.Proportion`) $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T166 `ArtinConjecture.AllFieldsProofs.Analysis` (216 files, 19,599 lines, 1,196 declarations)

**What it builds.** Proves the $p$-adic analytic pairing, Koszul permutation gluing, theta analytic continuation, and Riesz-tower finiteness/freeness lemmas imported by `EveryField.Analysis` in `T011` (`AnalyticPairing` 5,091 lines, `CoefficientValues` 3,230 lines, `AnalyticProduct` 2,664 lines, `AnalyticSubquotient` 2,340 lines, `EigenvalueSupport` 2,060 lines, `ThetaAnalyticContinuation` 1,685 lines, `KoszulPermutation` 1,218 lines, `ContinuationTwist` 846 lines, `RieszInclusion` 209 lines, `RieszFiniteness` 141 lines, `RieszTower` 70 lines, `RieszFreeness` 45 lines).

**Main objects.**
- `ArtinAllFieldsProofs.KoszulPermutation.PermTw.Rep` (`ArtinConjecture.AllFieldsProofs.Analysis.KoszulPermutation.RepresentedOperators:12`): expresses $p^{ne} F = l \cdot \mathrm{id}_W + \sum_a s_a \circ (p^e X_a - y_a \cdot \mathrm{id}_W)$ with $l \mid p^{nb}$ and $[s_a, X_{a'}] = 0$, bounding torsion in Koszul eigenspace quotients uniformly in $n$. *Comparison:* quantitative $p$-power Koszul nullstellensatz / spectral localization bound over integral $p$-adic rings.

**Main theorems.**
- `pair_value'` (`ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.PairValue:15`), `exists_scal` (`...CoefficientValues.ScalarExistence:20`), and `coef_value` (`...CoefficientValues.CoefficientValue:18`): evaluate the $p$-adic `PairMeasure` at far locally algebraic characters $y \in S.\mathrm{far}(\mathfrak{E}, \mathbb{C}_p)$ with trivial finite part ($y.\eta = 1$) and integer weights $\ge N + D(\sigma)$ on box monomial test functions, matching classical algebraic periods up to units $u : \mathbb{Z} \to \mathbb{C}_p^\times$.

**Links.**
- *Imports out (edges):* `T011 AllFields.EveryField` (181), `T016 SolubleLayers.LinearMethod` (18), `Mathlib` (9), `T322` (3), `T048`, `T222`, `T449`, `T146` (1 each).
- *Imported by (edges):* `T011 AllFields.EveryField` (43), `T052 AllFieldsProofs.EveryField` (1).
- *Declaration reach:* 1,129 / 1,196 declarations reached from Exit EF (`208 / 215` modules).

**Results fed.** Directly backs `EveryField.Analysis` in `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T185 `ArtinConjecture.AllFieldsProofs.Operators` (159 files, 16,857 lines, 1,071 declarations)

**What it builds.** Proves the measure-twist equivariance, Fourier Riemann-sum identities, $\Gamma$-kernel retractions/extensions, and $\kappa$-uniqueness theorems backing `EveryField.Operators` in `T011` (`FourierRiemannSums` 1,887 lines, `MeasureTwist` 1,785 lines, `PreKernelLift` 1,313 lines, `KappaUniqueness` 1,120 lines, `PreKernelBoxes` 919 lines, `TwistProportionality` 878 lines, `WildBoundarySums` 820 lines, `GammaKernel` 709 lines, `FiniteOrderSeparation` 565 lines, `GammaKernelExtension` 558 lines, `GammaKernelRetraction` 535 lines, `BoundaryMeasure` 482 lines, `HidaResolution` 210 lines).

**Main objects.**
- `ArtinAllFieldsProofs.BlockConjugationInduction.hecke` and `eig` (`ArtinConjecture.AllFieldsProofs.Operators.HidaResolution.Defs:52, 69`): parabolic Hecke endomorphisms on compactly induced Iwahori complexes `CompactIndFromIwahori X δ B J W n` and their wild-weight parabolic torus eigenvalues $X.\mathrm{wt}(\mathrm{wild}_p(K), \delta, \dots) \in R^\times$. *Comparison:* Emerton/Hida compactly induced Iwahori–parahoric $U_p$ operators and ordinary weight eigenvalues.

**Main theorems.**
- `exists_twist` (`ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.TwistTheorem:24`): for any topologically unipotent character $\eta : G \to \Lambda^\times$ ($\eta(g) - 1 \in \mathfrak{m}_\Lambda$), constructs a $\mathbb{Z}_p^\times$-unit distribution $v$ expressing the character-twisted measure `E.twist η hη (mu F s S Λ f α)` as an adic $v$-integral over central translates $\mathrm{cen}_{N,F}(z) \cdot g$ weighted by $\eta(\det(\mathrm{cen}_{N,F}(z) g))^{-1}$.
- `riemann_eq_gridSum` (`...FourierRiemannSums.FourierEquivariance:20`): equates stage adelic Fourier–Riemann operator sums with finite lattice grid sums `gridSum 𝔰.j (fval 𝔰 Y l) m`.

**Links.**
- *Imports out (edges):* `T011 AllFields.EveryField` (96), `T016 SolubleLayers.LinearMethod` (31), `Mathlib` (19), `T081` (6), `T048` (5), `T103` (4), `T221` (2).
- *Imported by (edges):* `T011 AllFields.EveryField` (39).
- *Declaration reach:* 992 / 1,071 declarations reached from Exit EF (`154 / 156` modules).

**Results fed.** Directly backs `EveryField.Operators` in `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T195 `ArtinConjecture.AllFieldsProofs.PatchedComplexes` (146 files, 16,050 lines, 1,234 declarations)

**What it builds.** Proves Noetherian finiteness and high-degree vanishing of arithmetic chain homology for compactly induced representations (`ArithmeticHomologyFiniteness` 8,651 lines) together with finite-slope Riesz rank uniformity across two-index ultraproduct stages (`StageUltrafilter₃`), chart base-change, diamond-operator $p$-power depth twists, and special-fiber lattice identifications (`ChartModule` 1,203 lines, `GroupRingLinkage` 1,104 lines, `ChartFiniteness` 933 lines, `ChartPrincipalSeries` 669 lines, `ChartSpecialFibre` 656 lines, `CoefficientExtension` 557 lines, `ChartTensorProduct` 466 lines).

**Main objects.**
- `ArtinAllFieldsProofs.DiamondOperatorTwists.ord` and `ChartModuleAtZeroLattices.lev` (`ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartModule.ChartLevel:21`, `...ChartSpecialFibre.LatticeIdentification:211`): $p^{\mathrm{depth}_p(w)}$-power orders and local unit congruence subgroups $(\mathcal{O}_{K_v}^\times)^{p^{\mathrm{depth}_p(v)}}$ controlling diamond-operator charts on patched complexes. *Comparison:* pro-$p$-Iwahori diamond-torus level filtration at places dividing $p$.

**Main theorems.**
- `finite_homology_chains_compactInduction` (`ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Finiteness:16`): over any Noetherian commutative ring $R$, for any compact-open subgroup $J \le \mathrm{GL}_N(\mathbb{A}_K^\infty)$ at a level $S$ and any finitely generated $R[J]$-module $W$, the homology $H_i\bigl(\mathrm{chains}_{X,S}(\mathrm{c\text{-}Ind}_J^{\mathrm{GL}_N(\mathbb{A}_K^\infty)} W)\bigr)$ is a finitely generated $R$-module in every degree $i$ (via Borel–Serre / Tits cell finiteness from `T313`).
- `stage_blk` (`...ChartFiniteness.BlockStages:14`): for a slope-$p^c$ tower $\pi$ supported on wild places $B.V \subseteq \mathrm{wild}_p(K)$, proves uniform Riesz `RankAt` bounds eventually along `StageUltrafilter₃`.

**Links.**
- *Imports out (edges):* `T011 AllFields.EveryField` (52), `T313 AllFieldsProofs.Finiteness` (23), `T125 AllFields.PatchedComplexes` (14), `T081` (12), `T453` (12), `Mathlib` (10), `T227`, `T335` (5 each).
- *Imported by (edges):* `T313 AllFieldsProofs.Finiteness` (29), `T052 AllFieldsProofs.EveryField` (18), `T011 AllFields.EveryField` (17), `T125 AllFields.PatchedComplexes` (12), `T120` (1).
- *Declaration reach:* 1,123 / 1,234 declarations reached from Exit EF (`139 / 146` modules).

**Results fed.** Directly backs `PatchedComplexes` in `T125` and `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T076 `ArtinConjecture.AllFieldsProofs.RankInduction` (545 files, 64,991 lines, 4,417 declarations)

**What it builds.** Supplies the deformation-theoretic, two-block Galois linking, potential-diagonalizability assembly, and eligible-automorphic-form counting proofs backing the inductive rank step $n \mapsto n+1$ in `T011` (`TwoFlagLocus` 7,752 lines, `PotentialDiagonalizability` 3,956 lines, `AutomorphicCount` 3,224 lines, `TwoBlockCocycles` 2,225 lines, `GaloisDerivation` 2,149 lines, `Linking` 1,808 lines, `ObstructionVanishing` 1,726 lines, `ErasingExistence` 1,553 lines, `BlockDiagonalSmooth` 1,408 lines, `TiedLocusFrames` 1,378 lines, `LocalBlockLemma` 1,316 lines, `ArtinianLifting` 1,228 lines, `PseudocharacterLifting` 1,216 lines). It glues tangent derivations across two-block reducible cuts $n = k + k'$, proves smoothness of block-diagonal and two-flag loci after killing local cocycle obstructions, and establishes lower bounds of order $\delta T(e)^{N(N+1)/4}$ on eligible pure matched points along `FieldTowers.Tower2`.

**Main objects.**
- `ArtinAllFields.EF.EveryFieldAutomorphy.Connects` and `PlainPotentiallyDiagonalisable` (`ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs:19, 26`, discharged here): two $N$-dimensional local representations $V, V'$ over a plain local field $\mathcal{K}/\mathbb{Q}_p$ are connected at Hodge weight `hodge C w` if over every finite $E_0/\mathbb{Q}_p$ there exist $E \ge E_0$, an $\mathcal{O}_E$-domain $B \in \mathrm{Dom}(E)$, and a lift $\rho : G_{\mathcal{K}} \to \mathrm{Mat}_n(B)$ ($N = n+1$) all of whose points $b \in B.\mathrm{Pt}$ specialize to crystalline representations of weight `hodge C w` and two of whose points specialize to $V$ and $V'$; `PlainPotentiallyDiagonalisable C w` asserts that any two unbroken $\mathbb{Z}_p$-integral representations $V, V'$ become connected over a plain Galois tower $\mathcal{K}'/\mathcal{K}$. *Comparison:* Barnet-Lamb–Gee–Geraghty–Taylor potential diagonalizability via connecting crystalline families over finite extensions of $\mathbb{Q}_p$, specialized to plain towers (`IsGaloisTower₂`).
- `ArtinAllFields.EF.EveryFieldAutomorphy.Count` (`...Automorphy.CountDefs:37`, proved in `AutomorphicCount.Main`): existence of a field tower $\mathrm{Tw}$ of rank $N = C.N$ and gap $\ge C.\kappa - 1$ over a CM ground field $k$ and $\delta > 0$ such that eventually at floor $e$, the number of points $t \in \mathrm{Tw}.\mathrm{Floor}(e)$ carrying an eligible, pure $p$-adic representation $r$ whose matched extensions satisfy weak base change is at least $\delta \cdot \mathrm{Tw}.T(e)^{N(N+1)/4}$. *Comparison:* new quantitative tower-density invariant driving the rank-induction locus intersection.
- `ArtinAllFieldsProofs.LocalCocycleObstruction.nil` (`ArtinConjecture.AllFieldsProofs.RankInduction.EquationCountObstructions.PlaceLift:23`): additive subgroup of allowed zero-erasure presentation elements $\{z \in \mathrm{Pres.el}(J) \mid z.e = 0,\; \mathrm{IsAllowedMatrix}_{s,C,T}(z.y),\; \mathrm{er}_Z(z.y) = 0\}$ controlling local place-lifting equation counts. *Comparison:* variant of Ramakrishna/Taylor local smooth-quotient tangent conditions adapted to two-block ribbon cuts.

**Main theorems.**
- `ArtinAllFieldsProofs.PotentialDiagonalisability.plainPotentiallyDiagonalisable_holds` (`ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Main:14`): for every constant package $C : \mathrm{Const}(p)$ and weight parameter $w \in \mathbb{N}$, $\mathrm{PlainPotentiallyDiagonalisable}(C, w)$ holds unconditionally (combining uniformizers, Kummer compatible-root plain towers, and the `T160` Frobenius-cycle core).
- `ArtinAllFieldsProofs.EligibleFormCount.count_top` (`...AutomorphicCount.Main:12`): for any CM ground field $k$ (`IsGround C k`) with $p - 1 \mid 2 C.b$, $p < C.N$, $2(p^2 - 1) \mid w$, and $\iota : \overline{\mathbb{Q}}_p \simeq \mathbb{C}$, $\mathrm{Count}(C, k, w, \iota)$ holds.
- `ArtinAllFieldsProofs.TwoBlockLinking.exists_src_tan` (`...Linking.TangentTriples:38`): for a two-block cut $C : \mathrm{Cut}(n)$ at prime $\mathfrak{p} \supseteq \mathrm{sols}(O,n,S) + \mathrm{tIdeal}(O,D,n,\{C.\mathrm{edge}\})$ of the universal ring $\mathcal{U}(O, D.K, n)$, lifts constituent $O$-linear tangent derivations $d_1, d_2$ on blocks $C.k, C.k'$ to a joint derivation $d \in \mathrm{Tan}\bigl((\mathrm{mk}_{\mathfrak{p}} \circ \mathrm{triv} \circ \Phi), \mathrm{srcIdeal}\bigr)$ agreeing with $d_1, d_2$ on block coordinates.

**Links.**
- *Imports out (edges):* `T011 AllFields.EveryField` (222), `T160 AllFieldsProofs.PotentialDiagonalizability` (96), `T193 AllFields.GaloisPoints` (53), `T170 AllFieldsProofs.AdelicLevels` (51), `T146 SolubleLayers.SelmerGroups` (26), `Mathlib` (24), `T024 GaloisFields.AutomorphicForms` (16), `T221` (12).
- *Imported by (edges):* `T160 AllFieldsProofs.PotentialDiagonalizability` (109), `T011 AllFields.EveryField` (84), `T170 AllFieldsProofs.AdelicLevels` (58), `T295 AllFieldsProofs.Selmer` (44), `T052` (4).
- *Declaration reach:* 4,010 / 4,417 declarations reached from Exit EF (`536 / 544` modules).

**Results fed.** Directly backs `EveryField.RankInduction` and potential diagonalizability in `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T109 `ArtinConjecture.AllFieldsProofs.CrystallineLifting` (250 files, 37,954 lines, 2,266 declarations)

**What it builds.** Constructs companion crystalline local Galois representations with prescribed well-separated Hodge–Tate weights and Frobenius eigenvalues over plain $p$-adic field extensions, kills tame/residual ramification over finite plain Galois towers, and links arbitrary crystalline points to a finite list of distinguished crystalline base points via connecting families (`ExteriorPowerPeriods` 1,347 lines, `CrystallineFamily` 1,335 lines, `GaloisActionOnPeriods` 1,273 lines, `CrystallineLiftingRing` 1,195 lines, `LatticeModification` 1,165 lines, `CharacterFamily` 1,114 lines, `UniformPeriodApproximation` 1,072 lines, `ExactPoleOrder` 1,067 lines, `CrystallinityFromPeriods` 1,030 lines, `TameRamificationKilling` 906 lines, `OrdinaryPath` 726 lines). Notice that `T109` imports $p$-adic Hodge theory and Kisin/crystalline lifting tools from outside `ArtinConjecture` (`Reciprocity.RegularWeight.PadicHodgeTheory` and `Functoriality.SmallRank.PadicHodgeTheory`).

**Main objects.**
- `ThetaMeasures.CrystallinePath.PlainFieldFrobeniusFamily` (`ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryFields.FrobeniusOccurrence:24`, proved in `OrdinaryPath.Main:15`): for every odd prime $p$, rank $n+1 \ge 2$, weight vector $h : \mathrm{Fin}(n+1) \to \mathbb{Z}$ with gap $h(i) \ge h(i+1) + 2$, integer $w$, and plain local field $\mathcal{K} \ge K_0(p)$, asserts the existence of plain Galois towers $\mathcal{K} \le \mathcal{K}_1 \le \mathcal{K}_2$, a family $V(E, a)$ of companion crystalline $(n+1)$-dimensional representations of $G_{\mathcal{K}_1}$ over totally ramified coefficient fields $E$ and distinguished Frobenius parameters $a$, and a finite list $(E'_j, a'_j)_{j < k}$ such that every $V(E, a)$ connects over $\mathcal{K}_2$ (after $\mathrm{GL}_{n+1}(\overline{\mathbb{Q}}_p)$-conjugation) to some $V(E'_j, a'_j)$ at weight $\mathrm{wt}(h, w)$. *Comparison:* variant of Berger–Breuil / Kisin crystalline lifting and ordinary-to-crystalline path connection tailored to separated Hodge–Tate gaps $\ge 2$ over plain towers.

**Main theorems.**
- `ArtinAllFieldsProofs.ResiduallyTrivialTowers.crystalline_path_identity_holds` (`ArtinConjecture.AllFieldsProofs.CrystallineLifting.OrdinaryPath.Main:15`): proves `ThetaMeasures.CrystallinePath.PlainFieldFrobeniusFamily p` for every prime $p$ (odd hypothesis inside the statement), combining Dwork/period approximations, exterior-power Frobenius bases, tame killing, and component bounds from `T300`.
- `ArtinAllFieldsProofs.ResiduallyTrivialTowers.chain` (`...OrdinaryPath.Main:21`): given `PlainPotentiallyDiagonalisable C w`, an unbroken integral representation $V'$, and a finite family $Q_0, \dots, Q_{k-1}$ of unbroken integral representations over plain extensions of $L_0 \ge \mathrm{UnramifiedQuadraticBase}(C)$, constructs a single common plain Galois tower $L/L_0$ over which $V'$ connects to every $Q_j$ at weight `hodge C w`.
- `ArtinAllFieldsProofs.TameResiduallyTrivialRestriction.tame_main` (`...ResiduallyTrivialRestriction.Main:14`): for any plain local field $\mathcal{K}_1/\mathbb{Q}_p$ and $n \in \mathbb{N}$, constructs a plain Galois tower $\mathcal{K}_2/\mathcal{K}_1$ (killing tame ramification up to index $p^{2(n+1)^2}$) such that every continuous $E$-valued representation $\rho : G_{\mathbb{Q}_p} \to \mathrm{GL}_{n+1}(\overline{\mathbb{Q}}_p)$ on $G_{\mathcal{K}_1}$ (with residue field of $E$ contained in $\mathbb{F}_{p^2}$) conjugates into an integral residually-trivial lift `IsLiftQ` on $G_{\mathcal{K}_2}$.

**Links.**
- *Imports out (edges):* `T300 AllFieldsProofs.DeformationComponents` (101), `T027 Reciprocity.RegularWeight.PadicHodgeTheory` (86), `T054 Functoriality.SmallRank.PadicHodgeTheory` (53), `T011 AllFields.EveryField` (46), `T222 SolubleLayers.PadicPeriods` (45), `T016 SolubleLayers.LinearMethod` (44), `T033` (18), `T015` (15).
- *Imported by (edges):* `T300 AllFieldsProofs.DeformationComponents` (99), `T011 AllFields.EveryField` (2).
- *Declaration reach:* 2,154 / 2,266 declarations reached from Exit EF (`247 / 249` modules).

**Results fed.** Directly feeds local crystalline path arguments in `T300` and `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T130 `ArtinConjecture.AllFieldsProofs.LFunctions` (290 files, 28,074 lines, 2,162 declarations)

**What it builds.** Constructs the Galois-equivariant Witt-valued Katz $p$-adic Eisenstein/Hecke measures over CM fields from Tate local zeta integrals, theta integrals, and Euler/$\Gamma$-factor products, proving uniqueness, Witt integrality, S-removal norm relations, and Artin-formalism induction factorization up to a fourth root of unity (`TateZetaIntegral` 3,050 lines, `ThetaIntegral` 2,621 lines, `GaloisKatzMeasure` 2,598 lines, `KatzMeasureRankOne` 2,485 lines, `KatzMeasureConstruction` 2,217 lines, `KatzMeasureExistence` 1,905 lines, `TateLocalTheory` 1,459 lines, `RankOneKatzMeasure` 1,408 lines, `KatzUniqueness` 1,282 lines, `KatzArtinFormalism` 1,243 lines, `KatzCocycleTransfer` 1,123 lines, `GammaFactorProduct` 1,035 lines).

**Main objects.**
- `ArtinAllFieldsProofs.Z.Gal` and `ArtinAllFieldsProofs.Z.val` (`ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Defs:32, 51`): the profinite ray-class quotient $\mathrm{Gal}(K, S) := (\mathbb{A}_K^\infty)^\times / \overline{K^\times \cdot U_K^S}$ outside a finite place set $S \subseteq \mathrm{HeightOneSpectrum}(\mathcal{O}_K)$, and the $p$-adic integral evaluation $\mathrm{val}(\theta, \chi) \in \mathbb{C}_p$ of a Witt-coefficient Iwasawa measure $\theta \in \Lambda_{W(\overline{\mathbb{F}}_p)}(\mathcal{G})$ against a continuous character $\chi : \mathcal{G} \to \mathbb{C}_p^\times$ as the uniform limit over open subgroups $U \le \mathcal{G}$ of finite Riemann sums. *Comparison:* classical idelic ray-class group $C_K^S$ and Katz/Mazur–Swinnerton-Dyer $p$-adic measure integration.
- `ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem` (`...GaloisKatzMeasure.Statement:16`): five-clause proposition on a standard $p$-adic CM base $B : \mathrm{Base}(p)$ asserting for trivial rank-one forms $\pi$ ($\pi.N = 1$, $\pi.\mathrm{euler}(v) = 1 - X$) over $G \le B.E$ and admissible moduli $S$: (1) `isKatz` interpolation of critical Hecke $L$-values, (2) `unique` determination on locally constant test functions, (3) `integral` values in `WittSubring p` on Witt-valued test functions, (4) `norm` Euler-factor removal $\mathrm{katz}(\pi, S \cup \{v\})(f) = \sum_{i=0}^{\pi.N} H_v(\pi)_i\, \mathrm{katz}(\pi, S)(g \mapsto f(\varphi^i g))$ for Frobenius $\varphi$ at $v \notin S$, and (5) `artin` base-change product $\mathrm{katz}(\pi_1, S, \chi) = u^{\pi.N} \prod_{i \in I} \mathrm{katz}(\pi, S, \chi \alpha_i)$ with $u^4 = 1$ across subgroups $G_1 \le G$ of finite index $|I| = [G:G_1]$. *Comparison:* Katz's 1978 *Inventiones* CM $p$-adic $L$-function theorem augmented with explicit Galois-induction Artin formalism up to $u \in \mu_4(\mathbb{C}_p)$.

**Main theorems.**
- `ArtinAllFieldsProofs.Z.Final.target_of_inputs` (`ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Main:8`): derives `Z.Target` (proving `KatzMeasureTheorem B` for standard bases) from reciprocity, Tate local functional equation, and local index inputs (`InputRec`, `InputTate`, `InputLocIndex`) combined with the Euler-product and $\Gamma$-product joins.
- `ArtinAllFieldsProofs.C.rankOneKatzMeasure_of_katzMeasureTheorem` and `main_of_katzMeasureTheorem` (`...RankOneKatzMeasure.Main:21, 26`): given `LocalCorrespondence.LLC`, global class field theory, $p$-adic Hecke-character avatars, and `KatzMeasureTheorem B` on standard bases, proves `ArtinAllFieldsProofs.C.RankOneKatzMeasure B` and `C.Main` (discharged unconditionally in `T491`).

**Links.**
- *Imports out (edges):* `T103 SolubleLayers.ZetaCocycles` (92), `T465 AllFieldsProofs.Statements` (54), `T439 AllFieldsProofs.ClassFieldTheory` (41), `T070 SolubleLayers.CharacterMainConjecture` (18), `T434` (16), `T087` (15), `Mathlib` (14), `T048` (8).
- *Imported by (edges):* `T491 AllFields.RankOne` (60), `T439 AllFieldsProofs.ClassFieldTheory` (38), `T465 AllFieldsProofs.Statements` (18), `T434` (5), `T423` (2), `T495` (1).
- *Declaration reach:* 1,995 / 2,162 declarations reached from Exit EF (`270 / 290` modules).

**Results fed.** Backs `T491` (`AllFields.RankOne`) $\to$ `T081` $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T170 `ArtinConjecture.AllFieldsProofs.AdelicLevels` (140 files, 19,056 lines, 1,282 declarations)

**What it builds.** Proves definite unitary group weak approximation away from $p$, conjugate-transpose frame local decompositions, CM half-$p$-place selections, highest-weight Hecke character congruence packages, and congruent-eigenform backward level transport between definite unitary algebras of rank $2n+1$ and $\mathrm{GL}_{2n+1}$ (`ResidualEigenform` 5,239 lines, `ResidualBasisIrreducibility` 1,870 lines, `TwistingCharacter` 1,651 lines, `CharacterCongruence` 797 lines, `CyclicPermutationPGroup` 765 lines, `CoefficientSystem` 733 lines, `CountingPlaces` 719 lines, `TwistedRepresentation` 662 lines, `WeakApproximation` 637 lines, `EigenformLifting` 548 lines).

**Main objects.**
- `ThetaMeasures.UnitaryWeakApproximationAtP.WaP` (`ArtinConjecture.AllFieldsProofs.AdelicLevels.UnitaryWeakApproximation.Defs:13`): for any CM field $k$, $n \ge 1$, and prime $p$ whose places above $p$ in $k$ are all split over $k^+$ ($\forall w \mid p,\; \bar{w} \neq w$), every finite-adelic unitary element $g \in U(\mathfrak{B})(\mathbb{A}_{k^+}^\infty)$ on the rank-$(2n+1)$ matrix algebra with involution $\mathfrak{B}$ factors for any identity neighborhood $V$ as $g = \gamma \cdot h \cdot h'$ with $\gamma \in U(\mathfrak{B})(k^+)$ rational, $h \in V$, and $h'_w = 1$ at all places $w \mid p$. *Comparison:* weak approximation at places dividing $p$ for quasi-split/split unitary groups over totally real fields (Kneser / Platonov–Rapinchuk), proved directly here for matrix algebras with conjugate-transpose involution when $p$ splits in $k/k^+$.

**Main theorems.**
- `ThetaMeasures.UnitaryWeakApproximationAtP.unitary_weakApproximation` (`ArtinConjecture.AllFieldsProofs.AdelicLevels.UnitaryWeakApproximation.Main:8`): proves `WaP` unconditionally from $p$-adic ball containment, adelic splitting at $p$, and rational-point density at $p$.
- `ThetaMeasures.CharacterCongruences.chi_facts` (`...HighestWeightCharacter.Main:18`): given `HighestWeightCharacterHypotheses k n p ι κ l W₀ P` on a CM field $k$ with definite archimedean weight $l$, proves the three character-congruence clauses `C1 ∧ C2 ∧ C3` controlling twisting characters on split $p$-adic halves $P$.
- `ArtinAllFieldsProofs.EigenvectorBackTransfer.back` (`...BackwardTransport.Main:15`): proves `CongruentEigenformsBackwardTransport`, lifting $p$-adic level-$m$ eigenforms on definite unitary principal congruence subgroups that are residually congruent ($\|c - \mathrm{nv}_D(\lambda_b)\| < 1$) to a base eigenform $\sigma_0$ back into the image `P.Tr '' CongruentEigenvectors(...)` of the conjugate-transpose frame.

**Links.**
- *Imports out (edges):* `T076 AllFieldsProofs.RankInduction` (58), `T024 GaloisFields.AutomorphicForms` (39), `T119 GaloisFields.PadicHodgeTheory` (15), `T290 GaloisFields.Assembly` (15), `T103` (14), `T016` (13), `T087` (13), `T017 Functoriality.SmallRank.TraceFormula` (12).
- *Imported by (edges):* `T076 AllFieldsProofs.RankInduction` (51).
- *Declaration reach:* 1,154 / 1,282 declarations reached from Exit EF (`134 / 140` modules).

**Results fed.** Directly feeds `T076` (`RankInduction`) $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T264 `ArtinConjecture.AllFieldsProofs.AutomorphicForms` (126 files, 10,720 lines, 658 declarations)

**What it builds.** Establishes uniform Betti-dimension bounds ($\le 2^{\ell_0(E,N)}$) on generalized Hecke eigenspaces in the arithmetic cohomology of $\mathrm{GL}_N$ over totally complex number fields, multiplicity-one line bounds for regular $p$-adic slope parameters on local principal-congruence invariants, and the balanced parabolic induction step via Kostant's Lie-algebra cohomology theorem (`HarmonicCochains` 1,860 lines, `SquareIntegrableDecay` 1,842 lines, `Descent` 1,756 lines, `BalancedEigensystems` 1,607 lines, `BalancedParabolicStep` 1,583 lines, `HarmonicEigenclasses` 1,131 lines, `BettiBound` 846 lines, `ClozelConjugation` 95 lines).

**Main objects.**
- `ThetaMeasures.gEig` and `ThetaMeasures.Betti` (`ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Defs:26`, `...BettiBound.Statement:21`): for a $\mathbb{C}$-algebra $T$ acting on a module $M$ and a character $\theta : T \to \mathbb{C}$, $\mathrm{gEig}(M, \theta) := \{x \in M \mid \forall t \in T,\; \exists n,\; (t - \theta(t))^n x = 0\}$ is the generalized eigenspace; `Betti` asserts that for every totally complex number field $E$, $N > 0$, algebraic weight $\mathrm{wt}$, cuspidal representation $\Pi$ of $\mathrm{GL}_N(\mathbb{A}_E)$ of weight $\mathrm{wt}$, prime $p$, principal congruence level $m$ supported above $p$, and non-archimedean valuation $v$ on $\mathbb{C}$ under which the $U_p$-parameters $x_{w,i}$ have strictly increasing valuations $v(x_{w,0}) < \dots < v(x_{w,N-1})$ at every $w \mid p$, the total $\mathbb{C}$-dimension across all cohomological degrees $k$ of $\mathrm{gEig}\bigl(H^k(\mathrm{GL}_N(E), \mathcal{V}_{\mathrm{wt}})_m, \theta\bigr)$ is bounded by $2^{\ell_0(E, N)}$ (where $\ell_0(E, N) = [E:\mathbb{Q}](N-1)/2$ is the exterior rank of the archimedean torus). *Comparison:* Clozel's 1990 *Ann. Arbor* cohomology dimension formula $\dim H^*(\text{cusp}, \Pi_f^K) = 2^{\ell_0}$ combined with regular-slopeJacquet-module multiplicity one at $p$ to extend the bound from harmonic cuspidal classes to the full generalized Hecke eigenspace.

**Main theorems.**
- `ThetaMeasures.line_holds` and `ThetaMeasures.betti_holds` (`ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Main:16, 18`): prove `Line` (dimension $\le 1$ of the regular-slope generalized $U_p$-eigenspace inside principal-congruence invariants of an irreducible local representation of $\prod_{w \in P} \mathrm{GL}_N(E_w)$) and `Betti` unconditionally.
- `ArtinAllFieldsProofs.P3_11.balancedStepOfKostant_holds` (`...BalancedParabolicStep.Main:5`): proves `BalancedStepOfKostant`, wiring Kostant's unipotent-radical cohomology decomposition and balanced eigensystem descent across standard parabolics of $\mathrm{GL}_{a+b}$.

**Links.**
- *Imports out (edges):* `T024 GaloisFields.AutomorphicForms` (56), `T029 Reciprocity.RegularWeight.AutomorphicForms` (17), `T098 GaloisFields.Statements` (13), `T346 AllFieldsProofs.HeckeAlgebras` (8), `T017` (7), `T281` (6), `T391` (6), `T043` (4).
- *Imported by (edges):* `T232 AllFields.Lifts` (31), `T011 AllFields.EveryField` (9), `T479` (2), `T584` (2), `T391` (2), `T496` (1).
- *Declaration reach:* 484 / 658 declarations reached from Exit EF (`108 / 126` modules).

**Results fed.** Directly feeds `T232` (`AllFields.Lifts`, classicality control) and `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T281 `ArtinConjecture.AllFieldsProofs.HomologicalAlgebra` (88 files, 9,706 lines, 805 declarations)

**What it builds.** Proves uniform virtual cohomological dimension bounds on $S$-arithmetic subgroups $\Gamma \le \mathrm{GL}_N(K)$ depending only on $(N, [K:\mathbb{Q}], |S|)$ via Minkowski's level-$3$ torsion-freeness theorem and finite-index permutation/tensor-induction resolutions, alongside Koszul and graded-polynomial resolutions for unipotent-radical Lie-algebra cohomology (`CharacteristicZeroChains` 2,447 lines, `TensorInduction` 2,415 lines, `UnipotentRadicalCohomology` 1,921 lines, `AcyclicModules` 1,088 lines, `PermutationResolutions` 798 lines, `HomologicalDimension` 653 lines, `FiniteDomination` 384 lines).

**Main objects.**
- `ArtinAllFieldsProofs.Dim.OfInjective`, `OfFiniteIndex`, `Rat`, and `Arith` (`ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Statement:9–25`): four propositions bounding `HomologicalDimensionLEOnAcyclic Γ b` (group homology/cohomology vanishing above degree $b$ on acyclic complexes): inheritance along injective homomorphisms $\Delta \hookrightarrow \Gamma$ (`OfInjective`), ascent from finite-index subgroups $\Delta \le \Gamma$ via tensor induction (`OfFiniteIndex`), uniform bound $b(N, r)$ for $\mathrm{GL}_N(\mathbb{Z}[1/n])$ whenever $n$ has $\le r$ prime factors (`Rat`), and uniform bound $b(N, d, r)$ for any subgroup $\Gamma \le \mathrm{GL}_N(K)$ over a number field $[K:\mathbb{Q}] \le d$ whose matrix entries have bounded denominators (controlled by a single scalar $c \in K^\times$) outside a set $S$ of $|S| \le r$ finite places (`Arith`). *Comparison:* Borel–Serre virtual cohomological dimension finiteness of $S$-arithmetic groups, proved constructively via restriction of scalars to $\mathrm{GL}_{Nd}(\mathbb{Z}[1/n])$, level-$3$ torsion-free congruence subgroups, and multiplicative Rim/Nakayama tensor induction rather than Serre's theorem on torsion-free finite-index transfer alone.

**Main theorems.**
- `ArtinAllFieldsProofs.Dim.homologicalDimension_bounds` (`ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Main:56`): proves `OfInjective ∧ OfFiniteIndex ∧ Rat ∧ Arith` unconditionally (exporting `ofInjective_closed`, `ofFiniteIndex_closed`, `rat_closed`, `arith_closed`).
- `ArtinAllFieldsProofs.P3_11.cutNCohKosL_holds` and `cutPolResG_holds` (`...UnipotentRadicalCohomology.KoszulCohomology:10`, `...GradedPolynomialResolution:6`): prove the Koszul-complex equivalence `CutNCohKosL` and Hochschild–Serre graded polynomial resolution `CutPolResG` for unipotent-radical cohomology on parabolic steps.

**Links.**
- *Imports out (edges):* `T423 AllFieldsProofs.Lattices` (9), `T081 AllFields.Complexes` (7), `T029 Reciprocity.RegularWeight.AutomorphicForms` (7), `Mathlib` (5), `T434 AllFieldsProofs.Adeles` (5), `T011` (4), `T227`, `T052` (2 each).
- *Imported by (edges):* `T232 AllFields.Lifts` (16), `T589 AllFieldsProofs.Assembly` (10), `T264` (6), `T434` (5), `T011` (2), `T052` (1).
- *Declaration reach:* 791 / 805 declarations reached from Exit EF (`87 / 88` modules).

**Results fed.** Wired directly by `T589` (`EfAuto.Step34`) and `T232` into `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T295 `ArtinConjecture.AllFieldsProofs.Selmer` (87 files, 8,849 lines, 483 declarations)

**What it builds.** Proves descending-chain stabilization of torsion dual Selmer cocycles along auxiliary level towers and deduces a formal-power-series Jacobian obstruction-vanishing criterion (`Smo.Der`) along $\mathbb{F}_p[[X]]$-valued Galois arcs when $p \nmid n + 1$ (`LiftingObstruction` 1,516 lines, `DualSelmerObstruction` 1,421 lines, `DualCocycleStabilization` 1,274 lines, `ObstructionCocycle` 890 lines, `TameLift` 551 lines, `ContinuousSections` 464 lines, `LayerCorrections` 435 lines, `WildDeterminant` 385 lines, `FreeComplement` 348 lines).

**Main objects.**
- `ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain.IsTorsionDualCocycle` and `DualCocyclesKillingNewPrimes` (used in `...Selmer.DualCocycleStabilization.Main:28`): dual Galois cochains along a mod-$p$ power-series arc $y : G_K \to \mathrm{Mat}_n(\mathbb{F}_p[[X]])$ that vanish on new primes added between levels $S_0 \le T$, forming a descending filtration whose stabilization at $S_1$ yields the obstruction-killing predicate `Good S₀ S y`. *Comparison:* Wiles/Khare–Wintenberger dual Selmer stabilization by killing dual classes via auxiliary primes, formulated over $\mathbb{F}_p[[X]]$-arcs rather than single residual points.

**Main theorems.**
- `ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain.good_of` (`ArtinConjecture.AllFieldsProofs.Selmer.DualCocycleStabilization.Main:28`): when $p \nmid n + 1$ and `DualCocyclesKillingNewPrimes y S₀ T` stabilizes for all $T \ge S_1 \ge S_0$ on a first-order surjective arc $y$, proves `Good S₀ S y` for every $S \ge S_1$.
- `ArtinAllFieldsProofs.JacobianObstructionVanishing.obstruction` (`...JacobianCriterion.ObstructionVanishing:17`): when $p \nmid n + 1$, `Good S₀ S y` holds, and $\pi : L[[X_1,\dots,X_m]] \twoheadrightarrow U(c, S)$ presents the universal CNL Selmer ring with power-series arc point $f : U(c, S) \to K_b(p)$, any obstruction functional $t$ on $\ker \pi$ is realized up to a nonzero scalar $u \neq 0$ in the integral domain $U(c, S)/\ker f$ by an $L$-derivation $d$ ($\forall x \in \ker \pi,\; d(x) = u \cdot t(x)$), proving generic formal smoothness along the arc.

**Links.**
- *Imports out (edges):* `T076 AllFieldsProofs.RankInduction` (44), `T011 AllFields.EveryField` (20), `Mathlib` (8), `T193`, `T146`, `T149` (2 each), `T520`, `T048` (1 each).
- *Imported by (edges):* `T076 AllFieldsProofs.RankInduction` (5).
- *Declaration reach:* 457 / 483 declarations reached from Exit EF (`86 / 87` modules).

**Results fed.** Backs formal smoothness of universal Selmer loci in `T076` $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T300 `ArtinConjecture.AllFieldsProofs.DeformationComponents` (95 files, 8,385 lines, 548 declarations)

**What it builds.** Computes the Krull dimension of geometrically irreducible crystalline deformation components (`IsComp`) via Kisin quotient rings and concatenates local crystalline families to leave ordinary components and connect Frobenius-parameter loci (`Statements` 4,150 lines, `ComponentDimension` 1,238 lines, `AuxiliaryFields` 795 lines, `Components` 495 lines, `TamePoints` 457 lines, `Families` 438 lines, `CrystallineLift` 332 lines, `ComponentExistence` 163 lines).

**Main objects.**
- `ArtinAllFieldsProofs.CrystallinePath.GeomIrr` and `IsComp` (`ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Defs:66, 71`): an $\mathcal{O}_E$-domain $B \in \mathrm{Dom}(E)$ is geometrically irreducible (`GeomIrr B`) if $\overline{\mathbb{Q}}_p \otimes_{\mathcal{O}_E} B$ has no zero-divisors modulo the intersection of point evaluations `bar b`; a pair $(X, \rho)$ is a crystalline component `IsComp 𝒦 m X ρ` if $\rho : G_{\mathcal{K}} \to \mathrm{Mat}_n(X)$ is an integral lift whose evaluations at all points $x \in X.\mathrm{Pt}$ are crystalline of Hodge–Tate weight $m$, $X$ satisfies `GeomIrr`, and $X$ satisfies finite-type dense generation. *Comparison:* irreducible components of Kisin's generic-fiber crystalline lifting space $\mathrm{Spec}\, R_{\bar{\rho}}^{\square, \mathrm{crys}, \mathbf{v}}[1/p]$.

**Main theorems.**
- `ArtinAllFieldsProofs.CrystallinePath.comp_dim` (`ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Dimension:18`): proves `ST.comp_dim`, equating the dimension of every crystalline component `IsComp 𝒦 (hodge C w) X ρ` after finite scalar extension $E_1/E$ with the Kisin crystalline lifting ring dimension ($N^2 + [\mathcal{K}:\mathbb{Q}_p]\binom{N}{2}$ for regular Hodge–Tate weights of rank $N = C.N$).
- `ArtinAllFieldsProofs.CrystallinePath.three` and `cor` (`...Families.Main:20`, `...Corollary.Main:13`): prove the path-concatenation statements `ST.three` and `ST.cor` (`EveryFieldAutomorphy.LocalPath.PathConcatenation`), joining product character/rank-two families across component intersections.

**Links.**
- *Imports out (edges):* `T109 AllFieldsProofs.CrystallineLifting` (99), `T011 AllFields.EveryField` (12), `T054 Functoriality.SmallRank.PadicHodgeTheory` (8), `T027 Reciprocity.RegularWeight.PadicHodgeTheory` (5), `T007` (4), `T016` (3), `T221`, `T222` (2 each).
- *Imported by (edges):* `T109 AllFieldsProofs.CrystallineLifting` (101), `T011 AllFields.EveryField` (2).
- *Declaration reach:* 532 / 548 declarations reached from Exit EF (`95 / 95` modules).

**Results fed.** Directly feeds `T109` and `EveryFieldAutomorphy.LocalPath` in `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T313 `ArtinConjecture.AllFieldsProofs.Finiteness` (56 files, 7,705 lines, 595 declarations)

**What it builds.** Constructs minimal bounded free/projective models over pro-$p$ and artinian local group rings, proves tensor-rank and mapping-cone rank bounds for patched chain complexes, and proves `FrameConstruction.Deforms` for neat fine group modules and their locally constant class-function twists (`FineGroupModule` 2,485 lines, `GroupRingMinimalModel` 1,056 lines, `BlockModelProP` 519 lines, `BlockPresentation` 508 lines, `TensorRank` 497 lines, `PermutationModuleFree` 337 lines, `MinimalModel` 305 lines, `MinimalComplexRank` 226 lines).

**Main objects.**
- `ArtinAllFieldsProofs.FineGroupModule.hyp` (`ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.Statement:13`): the induced neat-level representation package `Hyp n R X T` built from a free $R$-module $F$ and a multiplicative character $w : \mathrm{GL}_n(\mathbb{A}_K^\infty) \to R^\times$ locally trivial near $1$ on the fine subgroup `𝔫.fine X S`. *Comparison:* Calegari–Geraghty /KT patched-complex neat-level module frame.

**Main theorems.**
- `ArtinAllFieldsProofs.FineGroupModule.deforms` and `deforms_ext` (`ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.Statement:16, 24`): for $n \neq 0$, characteristic-$p$ coefficient ring $R$ (`(p : R) = 0`, `IsSt p R`), free $R$-module $F$, levels $S \subseteq T$, and $q = p^{e+1}$, proves `FrameConstruction.Deforms q (hyp X 𝔫 R F S T w)` and its $q$-extension `deforms_ext`.
- `ArtinAllFieldsProofs.FineGroupModule.deforms_tw` (`...Deformation.TwistedModule:40`): proves `FrameConstruction.Deforms q` after twisting by any locally constant idelic class character $\chi : (\mathbb{A}_K^\infty)^\times \to R^\times$, using factorial congruence triviality $\mathrm{cong}(j!, K, n)$.

**Links.**
- *Imports out (edges):* `T011 AllFields.EveryField` (57), `T195 AllFieldsProofs.PatchedComplexes` (29), `T081 AllFields.Complexes` (13), `T227`, `Mathlib` (4 each), `T322` (3), `T335` (1).
- *Imported by (edges):* `T195 AllFieldsProofs.PatchedComplexes` (23), `T052 AllFieldsProofs.EveryField` (17), `T011 AllFields.EveryField` (7).
- *Declaration reach:* 417 / 595 declarations reached from Exit EF (`35 / 55` modules).

**Results fed.** Backs `T195`, `T052`, and `FrameConstruction` in `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T330 `ArtinConjecture.AllFieldsProofs.RankOne` (61 files, 6,418 lines, 305 declarations)

**What it builds.** Proves $p$-adic jet continuation of rank-one $\xi$-elements along analytic character curves with non-parallel Hodge–Tate weights ($p \ge 7$) and proves the rank-one $S$-unit Koszul–Bockstein cap-product identity over local $\mathbb{Z}_p$-algebras (`ContinuationAlongCurve` 3,515 lines, `RankOneKoszul` 841 lines, `ElementaryDivisors` 681 lines, `LaplaceSumSmithForm` 584 lines, `CohomologyCoordinates` 293 lines, `CentreConditions` 181 lines, `JetLaplaceSum` 130 lines).

**Main objects.**
- `ArtinAllFields.EF.Companions₂.Path` and `collisionCount` (used in `ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.JetContinuation:28`): an analytic curve $\gamma$ on the local character torus $\mathcal{T}_u$ over a complete $\mathbb{C}_p$-extension $C$ at non-parallel weight $m : \mathrm{Emb}_p(K_u) \to \mathbb{Z}$ ($\exists \sigma, \tau,\; m(\sigma) \neq m(\tau)$), together with the count $e \le \mathrm{collisionCount}(t, m, [k])$ of weight collisions bounding the Taylor-jet vanishing order $X^e$. *Comparison:* new analytic jet-factorization package for rank-one companion points in `EveryField.Companions₂`.

**Main theorems.**
- `ArtinAllFieldsProofs.RankOneLaplace.cont_jet` (`ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.JetContinuation:28`): for $p \ge 7$, given a good rank-one point `.ofChar χ` of cyclotomic weight $k$, an exact Laplace/jet datum `IsExact`, and a non-parallel weight path $\gamma$, constructs a formal power-series half-form family $c'$ over $C[[X]]$ and $e \le \mathrm{collisionCount}(t, m, [k])$ such that for every deep level $T' \ge_{\mathrm{deep}} S$ and tame retraction $r$, $\gamma.\mathrm{jet}(f) = U \cdot X^e \cdot r.\xi(c')$ with $U \in C[[X]]^\times$ a unit and $g(\gamma.\chi) \neq 0$.
- `ArtinAllFieldsProofs.RankOneKoszulBockstein.kos_main` (`...RankOneKoszul.Main:22`): for an $S$-unit dual character basis $(u_0, \dots, u_r; \tau, \psi)$ and a $p$-power-order character $\chi : (\mathbb{A}_K^\infty)^\times \to R^\times$ trivial mod $\ker(\varphi : R \twoheadrightarrow R')$ where $p = 0$ in $R'$, constructs degree-$|J|$ linear functionals $k_J : C_*(X.\mathrm{one}(S, \chi)) \to R$ satisfying the Koszul Bockstein boundary formula $k_J(dx) = \sum_{a \notin J} (-1)^{|\{b \in J \mid b < a\}|} (\chi(u_{a+1}) - 1) k_{J \cup \{a\}}(x)$ and reducing in $R'$ (up to $\pm 1$ and boundaries) to the iterated cap-product mass $\mathrm{mass}_{R'}(\prod_{a \in J} \mathrm{cap}_a(\bar{x}))$.

**Links.**
- *Imports out (edges):* `T011 AllFields.EveryField` (31), `T016 SolubleLayers.LinearMethod` (13), `T081 AllFields.Complexes` (5), `Mathlib` (4), `T070` (2).
- *Imported by (edges):* `T011 AllFields.EveryField` (3).
- *Declaration reach:* 249 / 305 declarations reached from Exit EF (`56 / 60` modules).

**Results fed.** Directly backs `EveryField.Companions₂` and rank-one Bockstein regulators in `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T346 `ArtinConjecture.AllFieldsProofs.HeckeAlgebras` (47 files, 5,622 lines, 363 declarations)

**What it builds.** Proves $p^c$-annihilation of away-from-$p$ Hecke operators on integral group homology $H_n(\mathrm{GL}_N(E), \mathcal{A}_{O,J,\sigma})$ and mod-$p^m$ finite-coefficient Schwartz homology whenever the corresponding $\mathbb{C}$-localized cuspidal coefficient cohomology $H^n(\mathrm{GL}_N(E), \mathcal{V}_\rho)_{\ker \theta}$ vanishes (`SchwartzHomology` 2,851 lines, `OrdinaryLine` 1,819 lines, `SchwartzLifting` 952 lines).

**Main objects.**
- `ArtinAllFieldsProofs.P3_11.SchwartzHomologyDuality` (`ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationLemmaStatements:61`): asserts that over any number field $E$, $N > 0$, prime-power congruence level $J$ of depth $p^b$ ($b \ge 1$) with tame level $J_t$, DVR $O \hookrightarrow \mathbb{C}$ over $\mathbb{Z}_p$ with finite residue field, $O$-free lattice $V$ contragredient via $B : V \to W^\vee$ to an algebraic representation $\rho$ of $\mathrm{GL}_N(E)$, and away-from-$p$ Hecke algebra $T \to \mathcal{H}_O(J_t)$, if the localization of $H^n(\mathrm{GL}_N(E), \mathcal{V}_\rho)$ at $\ker(\theta : T_{\mathbb{C}} \to \mathbb{C})$ vanishes, then there exist $t \in T$ with $\theta(\beta(t)) \neq 0$ and $c \in \mathbb{N}$ such that $p^c$ kills $H_n(\mathrm{GL}_N(E), t)$ on the compactly induced Schwartz representation `leftTranslationRep₄ O J σ`. *Comparison:* torsion/characteristic-$0$ Hecke duality bridge (compare Scholze 2015 / Newton–Thorne torsion-cohomology localization), proved via Haar-measure duality pairing and universal coefficients (`tors` in `SaturatedBoundaries:112`).

**Main theorems.**
- `ArtinAllFieldsProofs.P3_11.schwartzHomologyDuality_holds` (`ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.Duality:11`): proves `SchwartzHomologyDuality` unconditionally.
- `ArtinAllFieldsProofs.P3_11.prop2bJoin2_holds` (`...SchwartzHomology.Annihilation:35`): combines `SchwartzHomologyDuality`, `P2LinkH2` (`T388`), Iwahori lifting, Shapiro finite generation, and universal coefficients to prove `Prop2bH2` (exact annihilation `map f = 0` on finite-$O$-module Schwartz homology $H_n(\mathrm{GL}_N(E), \mathrm{SchwartzModule.rho}(M))$ for a single $t \in T$ with $\theta(\beta(t)) \neq 0$ at sufficiently deep level $b \ge b_0$).

**Links.**
- *Imports out (edges):* `Mathlib` (16), `T048 ForMathlib` (5), `T116 Functoriality.SmallRank.Adeles` (3), `T496 AllFieldsProofs.PadicGroups` (3), `T154` (2), `T104`, `T090`, `T038` (1 each).
- *Imported by (edges):* `T232 AllFields.Lifts` (16), `T264 AllFieldsProofs.AutomorphicForms` (8), `T496 AllFieldsProofs.PadicGroups` (4).
- *Declaration reach:* 171 / 363 declarations reached from Exit EF (`23 / 47` modules).

**Results fed.** Backs classicality/torsion-annihilation control in `T232` (`AllFields.Lifts`) and `T264` $\to$ `T108`/`T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T367 `ArtinConjecture.AllFieldsProofs.RigidSpaces` (25 files, 4,710 lines, 200 declarations)

**What it builds.** Despite the folder name `RigidSpaces`, this topic contains no Tate, Berkovich, or Huber rigid analytic geometry: it proves the commutative and homological algebra of Cohen–Macaulay rings, regular sequences, Auslander–Buchsbaum / regular local ring factorization, Kunz's $F$-finite prime-closure dimension step in characteristic $p$, and regular-sequence preservation under multivariate formal power series and adic completions, discharging the deferred algebra lemmas of `T322 AllFields.RigidSpaces` (`CohenMacaulayRings` 865 lines, `AuslanderBuchsbaum` 835 lines, `KunzHeightFormula` 793 lines, `RegularSequences` 533 lines, `CotangentAndFlatness` 437 lines, `TangentVectors` 367 lines, `CohenMacaulayFlatness` 346 lines, `RegularityAscent` 299 lines, `RegularLocalization` 158 lines, `RegularityDescent` 77 lines).

**Main objects.**
- `ArtinAllFields.IsCM` (`ArtinConjecture.AllFields.RigidSpaces.Defs:7`, instances and permanence proved here): a commutative ring $A$ satisfies `IsCM A` if for every prime ideal $P \subset A$ there exists a list $l$ of elements of $P$ forming a weakly regular sequence on $A$ (`RingTheory.Sequence.IsWeaklyRegular A l`) with $\mathrm{ht}(P) \le \mathrm{length}(l)$. *Comparison:* classical Cohen–Macaulay condition ($\mathrm{depth}(P, A) \ge \mathrm{ht}(P)$ at every prime $P$); note again that the namespace `RigidSpaces` refers only to its consumer role in Riesz/operator localization over CNL rings in `T322`, not rigid analytic spaces.

**Main theorems.**
- `ArtinAllFieldsProofs.RRegular2.exists_gen_seq` and `prime_head` (`ArtinConjecture.AllFieldsProofs.RigidSpaces.AuslanderBuchsbaum.Main:44, 69`): in a regular local Cohen–Macaulay ring $A$, the maximal ideal $\mathfrak{m}_A$ is generated by a weakly regular sequence of length $\mathrm{spanFinrank}(\mathfrak{m}_A)$, and assuming regular local rings are domains (`hDom`, supplied via `T497` / Auslander–Buchsbaum), the first generator $x$ of any such minimal regular generating sequence is a prime element (`Prime x`), giving UFD/regularity induction.
- `ArtinAllFieldsProofs.RTangent1.kunz_pdim_eq_succ_of_covBy` (`...KunzHeightFormula.PrimeChains:56`): in a Noetherian $F$-finite commutative ring $A$ (`FFinite p A`), for any immediate prime cover $P \subsetneq Q$ with $p \in P$ and no intermediate prime $P \subsetneq J \subsetneq Q$, $\mathrm{primeClosureDim}(P) = \mathrm{primeClosureDim}(Q) + 1$ (Kunz's 1976 catenarity/Frobenius-degree height formula $[k(P) : k(P)^p] = p \cdot [k(Q) : k(Q)^p]$).
- `ArtinAllFieldsProofs.RCm3.mvPowerSeries_seq` (`...CohenMacaulayFlatness.PowerSeriesCompletions:5`): prepending the variables $(X_i)_{i \in \sigma}$ to a weakly regular sequence $l \subseteq \mathfrak{m}_A$ on a local ring $A$ gives a weakly regular sequence of length $|\sigma| + |l|$ in $\mathfrak{m}_{A[[X_\sigma]]}$.

**Links.**
- *Imports out (edges):* `Mathlib` (19), `T322 AllFields.RigidSpaces` (11), `T221 SolubleLayers.Algebra` (6), `T497 AllFieldsProofs.FiniteFreeResolutions` (6), `T048` (1).
- *Imported by (edges):* `T322 AllFields.RigidSpaces` (14).
- *Declaration reach:* 187 / 200 declarations reached from Exit EF (`24 / 25` modules).

**Results fed.** Directly backs `T322` (`AllFields.RigidSpaces`) $\to$ `T125`/`T108`/`T096`/`T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T377 `ArtinConjecture.AllFieldsProofs.GaloisCohomology` (41 files, 4,198 lines, 294 declarations)

**What it builds.** Proves Tate's local Euler–Poincaré characteristic formula for $\mathbb{Q}_p$-representations $V = \mathbb{Q}_p^m$ of open finite-index subgroups $H \le G_{\mathbb{Q}_p}$ by comparing $p^{k \cdot \dim_{\mathbb{Q}_p} H^1(H, V)}$ against the cardinalities $h_1(p, k, H, R) = |H^1(H, \mathbb{Z}_p^m / p^k \mathbb{Z}_p^m)|$ of torsion reductions modulo $p^k$ via König's lemma and finite-module Tate Euler characteristics (`LocalEulerCharacteristic` 1,955 lines, `H1UpperBound` 1,211 lines, `H1LowerBound` 611 lines, `LocalTateDuality` 421 lines).

**Main objects.**
- `ArtinGalois.TateEulerIntegralRep.H1CardLowerBound` and `H1CardUpperBound` (`ArtinConjecture.AllFieldsProofs.Statements.LocalEulerCharacteristic.IntegralRepresentation:43, 50`, proved here): for any finite-index $H \le \Gamma_p = G_{\mathbb{Q}_p}$ and integral matrix representation $R : \Gamma_p \to \mathrm{Mat}_m(\mathbb{Z}_p)$, `H1CardLowerBound p` bounds $p^{kn} \le C \cdot |H^1(H, T/p^k T)|$ for any $n$ $\mathbb{Q}_p$-linearly independent classes in $H^1(H, V)$, while `H1CardUpperBound p` bounds $|H^1(H, T/p^k T)| \le C \cdot p^{k \dim_{\mathbb{Q}_p} H^1(H, V)}$. *Comparison:* standard $p^k$-torsion approximation deriving the $\mathbb{Q}_p$-vector-space local Euler–Poincaré formula $\dim H^1(H, V) = \dim H^0(H, V) + \dim H^0(H, V^*(1)) + m [G_{\mathbb{Q}_p} : H]$ from Tate's finite-coefficient formula $|H^1| / (|H^0| \cdot |H^2|) = p^{km [G_{\mathbb{Q}_p} : H]}$.

**Main theorems.**
- `ArtinGalois.TateEulerIntegralRep.h1CardUpperBoundAllPrimes_holds` (`ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.Main:73`): proves `H1CardUpperBound p` for all primes $p$.
- `ArtinGaloisProofs.IntegralLimitGrowth.integralRepEulerFormula_of_h1_card_bounds` (`...LocalEulerCharacteristic.IntegralRepresentation:28`): combines `LevEq p` ($|H^1(H, T/p^k T)| = |H^0(H, T/p^k T)| \cdot |H^0(H, T^*(1)/p^k)| \cdot p^{km [G_{\mathbb{Q}_p}:H]}$), `H0Grow p`, `H1CardLowerBound p`, and `H1CardUpperBound p` via exponential growth comparison $p^{ka} \le C p^{kb} \implies a \le b$ (`exp_le`) to prove finite-dimensionality of $H^1(H, V)$ and exact equality $\dim_{\mathbb{Q}_p} H^1(H, V) = [G_{\mathbb{Q}_p}:H]\, m + \dim_{\mathbb{Q}_p} H^0(H, V) + \dim_{\mathbb{Q}_p} H^0(H, V^*(1))$.

**Links.**
- *Imports out (edges):* `T465 AllFieldsProofs.Statements` (13), `T054`, `T121`, `T063`, `T216`, `T119`, `T222` (1 each).
- *Imported by (edges):* `T109 AllFieldsProofs.CrystallineLifting` (8).
- *Declaration reach:* 35 / 294 declarations reached from Exit EF (`6 / 41` modules).

**Results fed.** Feeds tangent-dimension counts in `T109` (`CrystallineLifting`) $\to$ `T300`/`T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T388 `ArtinConjecture.AllFieldsProofs.RepresentationTheory` (32 files, 3,826 lines, 230 declarations)

**What it builds.** Constructs $O$-free integral highest-weight / Iwahori extremal-vector lattices (`Dat`) contragredient to complex algebraic representations of $\mathrm{GL}_N(E)$ (`P2LinkH2`, matching Borel–Weil weights with $p^b$-congruence Iwahori characters) and proves Weyl's unitary-trick complete reducibility and polynomial decomposition for complex algebraic representations of products of general linear groups (`AlgebraicRepresentations` 2,254 lines, `IntegralHighestWeight` 1,458 lines, `Burnside` 77 lines, `BorelWeil` 37 lines).

**Main objects.**
- `ArtinAllFieldsLemmas.HighestWeightLatticeDatum.Dat` (`ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.ExtremalVectorData:13`): for a commutative ring $O$, group $G$, lower/upper subsets $\mathrm{Lo}, \mathrm{Up} \subseteq G$, congruence family $\mathrm{Cg} : O \to \mathcal{P}(G)$, and character function $\chi : G \to O$, `Dat O Lo Up Cg χ` asserts the existence of a finite free $O$-module $V$ with $G$-action $\rho$, extremal vector $v \in V$, and dual functional $\ell : V \to_O O$ with $\ell(v) = 1$, $\rho(g) v = \chi(g) v$ on $\mathrm{Lo}$, $\ell \circ \rho(g) = \chi(g) \ell$ on $\mathrm{Up}$, and $\rho(g) x - x \in q V$ for all $g \in \mathrm{Cg}(q)$. *Comparison:* integral Weyl/Borel–Weil highest-and-lowest-weight lattice datum linking complex algebraic coefficient systems to mod-$p^b$ Iwahori induction (`IwahoriModuleHypotheses` in `T346`).

**Main theorems.**
- `ArtinAllFieldsProofs.P3_11.p2LinkH2_holds` (`ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.IntegralComplexComparison:5`): proves `P2LinkH2`, constructing for any totally complex $E$, strictly decreasing algebraic weight $k : \mathrm{Hom}(E, \mathbb{C}) \to \mathrm{Fin}\,N \to \mathbb{Z}$, and weight-$k$ representation $\rho$ of $\mathrm{GL}_N(E)$ a threshold $b_0$ such that for all levels $b \ge b_0$, there exists a finite free $O$-lattice $(V, \sigma, v, \ell)$ on the $p^b$-Iwahori congruence subgroup $J$ satisfying `IwahoriModuleHypotheses` and `IsContragredientLattice` to $\rho$.
- `ArtinAllFieldsLemmas.UnitaryTrickReducibility.exists_invariant_complement_of_star` (`...AlgebraicRepresentations.CompleteReducibility:17`): proves invariant complementation $X = B \oplus W$ for complex matrix group representations $\rho : H \to \mathrm{Mat}_m(\mathbb{C})$ intertwined via an injective matrix $C$ with a conjugate-transpose-closed representation $R_1$ ($\forall z,\; \exists z',\; R_1(z)^H = R_1(z')$, i.e., Weyl's compact unitary trick).

**Links.**
- *Imports out (edges):* `Mathlib` (12), `T391 AllFieldsProofs.LieTheory` (8), `T496 AllFieldsProofs.PadicGroups` (3), `T024`, `T098` (2 each), `T001`, `T151`, `T042` (1 each).
- *Imported by (edges):* `T232 AllFields.Lifts` (16), `T391` (4), `T264`, `T170`, `T011`, `T346` (1 each).
- *Declaration reach:* 182 / 230 declarations reached from Exit EF (`25 / 32` modules).

**Results fed.** Supplies `P2LinkH2` to `T346`/`T232` (`AllFields.Lifts`) and `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T391 `ArtinConjecture.AllFieldsProofs.LieTheory` (43 files, 3,729 lines, 301 declarations)

**What it builds.** Proves Kostant's Lie-algebra cohomology theorem for the unipotent radical $\mathfrak{u}_{a,b}$ of a maximal parabolic $P_{a,b} \subset \mathrm{GL}_{a+b}$ across $r$-fold multi-block products (corresponding to complex embeddings $\tau : E \hookrightarrow \mathbb{C}$) via the Casimir identity, $\rho$-shifted Weyl weight norms, and an explicit algebraic Koszul exterior complex model (`KostantTheorem` 2,099 lines, `KoszulComplexModel` 1,630 lines).

**Main objects.**
- `ArtinAllFieldsProofs.P3_11.LeviExplicitStructure` and `LeviExplicitStructureOfWeight` (`ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.LeviDataDefs:10, 48`): equips a rational representation $W : \mathrm{GL}_{a+b}(E) \to \mathrm{Mat}_\delta(\mathbb{C})$ with a polynomial multi-embedding model $R : \mathrm{GL}_{a+b}(\mathbb{C})^{\mathrm{Hom}(E,\mathbb{C})} \to \mathrm{Mat}_\delta(\mathbb{C})$ (up to $\det^{-e_0}$), mutual inverse coordinate matrices $P_m, P_n$ identifying $\mathbb{R}^\kappa$ with the unipotent block $\mathrm{Mat}_{a \times b}(\mathbb{C})^{\mathrm{Hom}(E,\mathbb{C})}$, unipotent action $U(y)$, and the exterior Koszul representation $W'$ of $\mathrm{GL}_a(E) \times \mathrm{GL}_b(E)$ on $\mathcal{P}(\kappa) \times \delta$. *Comparison:* explicit matrix-coordinate model of the Chevalley–Eilenberg / Koszul complex $\Lambda^\bullet \mathfrak{u}_{a,b}^\vee \otimes V_\lambda$ as a module over the Levi factor $\mathrm{GL}_a \times \mathrm{GL}_b$.

**Main theorems.**
- `ArtinAllFieldsLemmas.KostantMultiBlockAssembly.sum_rhoShift_sq`, `perm_weight`, and `hull_joint` (`ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.Assembly:8, 57, 75`): prove the $\rho$-shifted norm identity $\sum_{k=0}^{n-1} (\lambda_k + n - 1 - k)^2 = c(\lambda) + (n-1)\sum_k \lambda_k + \sum_k (n-1-k)^2$, Weyl-permutation existence of nonzero weight vectors across $r$ commuting $\mathfrak{gl}_n$-blocks (`BlocksCommute E`), and containment of all joint weights of an irreducible joint highest-weight module inside the Weyl hull, yielding Kostant's eigenvalue separation between distinct minimal parabolic Weyl representatives in $H^q(\mathfrak{u}_{a,b}, V_\lambda)$.

**Links.**
- *Imports out (edges):* `T388 AllFieldsProofs.RepresentationTheory` (4), `Mathlib` (3), `T029 Reciprocity.RegularWeight.AutomorphicForms` (2), `T264 AllFieldsProofs.AutomorphicForms` (2), `T098`, `T042` (1 each).
- *Imported by (edges):* `T232 AllFields.Lifts` (23), `T388 AllFieldsProofs.RepresentationTheory` (8), `T264 AllFieldsProofs.AutomorphicForms` (6).
- *Declaration reach:* 289 / 301 declarations reached from Exit EF (`43 / 43` modules).

**Results fed.** Supplies Kostant boundary-cohomology weight shifts to `T264` (`BalancedParabolicStep`) and `T232` (`AllFields.Lifts`) $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T423 `ArtinConjecture.AllFieldsProofs.Lattices` (21 files, 2,805 lines, 236 declarations)

**What it builds.** Serves two lattice consumers: (1) for `T281 HomologicalAlgebra`, proves acyclicity of the ordered simplicial chain complex of $\mathbb{Z}[1/n]$-lattice windows for $\mathrm{GL}_N$ via explicit prism chain homotopies (`LatticeChainComplex` 1,669 lines); and (2) for `T130 LFunctions`, proves Witt-ring integrality and volume nonvanishing of self-dual CM lattice constants (`SelfDualVolume` 682 lines) and constructs adelic $\mathrm{GL}_1(K) \times \mathrm{GL}_1(K)$ pair configurations (`LatticePairConfiguration` 454 lines).

**Main objects.**
- `ArtinAllFieldsProofs.Dim.OrderedSimplex`, `aug`, and `push` (`ArtinConjecture.AllFieldsProofs.Lattices.LatticeChainComplex.OrderedChains:15, 26, 30`): the simplicial chain complex $\mathbb{Z}[\mathrm{OrderedSimplex}(A, i)]$ of admissible chains $v_0 < \dots < v_i$ in a poset $(V, A)$ of $\mathbb{Z}[1/(n\ell)]^N$-lattices, with augmentation $\mathrm{aug}$ and endomorphism pushforward $\mathrm{push}(A, \varphi, i)$. *Comparison:* Serre/Quillen poset nerve complex of the Bruhat–Tits building of $\mathrm{GL}_N(\mathbb{Q}_\ell)$ restricted to bounded windows `LatticeWindow N n ℓ k b j`.

**Main theorems.**
- `ArtinAllFieldsLemmas.PrismHomotopyAbove.key` and `LatticeChainAcyclicity.kills_step` (`ArtinConjecture.AllFieldsProofs.Lattices.LatticeChainComplex.PrismHomotopyAbove:68`, `...Acyclicity:34`): prove the simplicial prism homotopy identity $\partial(h_0(\varphi)(l)) + h(\varphi)(\partial_0(l)) = [\varphi(l)] - [l]$ for monotone contracting poset maps $\varphi : V \to V$, contracting lattice windows step-by-step to a single base lattice (`kills_point`) to give exactness in all degrees (`Kills A U`).
- `ArtinAllFieldsProofs.Z.X.headUnit_holds` and `headCfg_holds` (`...SelfDualVolume.WittUnit:81`, `...LatticePairConfiguration.Main:11`): prove `HeadUnit` ($w_0(\iota, \iota_E, B, X) \in W(\overline{\mathbb{F}}_p)$ and $c_A \cdot \mathrm{vol}_B(P) \neq 0$ for standard imaginary-quadratic split CM data) and `HeadCfg` (fitting stabilizer-pair configurations `ArtinSoluble.Z.K.Config E n` to rank-one adelic pairs $a, a' \in \mathrm{GL}_1(\mathbb{A}_K^\infty)$).

**Links.**
- *Imports out (edges):* `Mathlib` (6), `T434 AllFieldsProofs.Adeles` (5), `T465 AllFieldsProofs.Statements` (4), `T070` (3), `T103`, `T130` (2 each), `T281`, `T087` (1 each).
- *Imported by (edges):* `T281 AllFieldsProofs.HomologicalAlgebra` (9), `T130 AllFieldsProofs.LFunctions` (3).
- *Declaration reach:* 225 / 236 declarations reached from Exit EF (`21 / 21` modules).

**Results fed.** Backs Bruhat–Tits lattice acyclicity in `T281` and Katz cocycle transfer in `T130` $\to$ `T491`/`T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T434 `ArtinConjecture.AllFieldsProofs.Adeles` (25 files, 2,495 lines, 186 declarations)

**What it builds.** Constructs idempotent place-split subfield coordinate homeomorphisms on finite adele matrix spaces (`SubfieldCoordinates` 826 lines), decomposes algebraic idele characters into smooth finite parts and embedding powers (`IdeleCharacters` 685 lines), proves torsion-free freeness of the principal level-$3$ congruence subgroup on rational/adelic quotients via $3$-adic valuation bounds (`LevelThreeSubgroup` 507 lines), and constructs finite idele-class representative sets together with free integral unit bases (`IdeleClassRepresentatives` 477 lines).

**Main objects.**
- `ArtinAllFieldsProofs.Z.X.HeadData` and `HeadPt` (`ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.IdeleClassRepresentatives:9`, `...KatzCocycleTransfer.SubfieldCoordinates:39`, proved here): `HeadData` packages an open factorizable subgroup $U = \prod_w U_w \le \mathrm{GL}_1(\mathbb{A}_K^\infty)$ (maximal compact outside $S$), a finite bijection $A \xrightarrow{\sim} \mathrm{GL}_1(\mathbb{A}_K^\infty) / (K^\times \cdot U)$ trivial at $S$, and a free $\mathbb{Z}$-basis $u : \mathrm{Fin}\,n \to \mathcal{O}_K^\times$ of $K^\times \cap U$ of rank $n = [K:\mathbb{Q}]/2 - 1$; `HeadPt` asserts that the place-split basis map `B.pt P` (using dual basis $B.d$ above $P$ and basis $B.b$ outside $P$) is a topological homeomorphism compatible with $p$-adic embeddings. *Comparison:* explicit idelic ray-class fundamental-domain decomposition and dual-lattice partial Fourier coordinate switch for CM Katz measures.

**Main theorems.**
- `ArtinAllFieldsProofs.Z.X.headData_holds` and `headPt_holds` (`ArtinConjecture.AllFieldsProofs.Adeles.IdeleClassRepresentatives.Main:7`, `...SubfieldCoordinates.FourierVariablePoint:25`): prove `HeadData` (using a torsion-killing congruence level at an $S$-place $w_0 \mid p$ and Dirichlet's unit theorem over totally complex $K$) and `HeadPt` (via complementary idempotents $\mathrm{idem}(P)^2 = \mathrm{idem}(P)$, $\mathrm{idem}(P) + \mathrm{idem}(P^c) = 1$).
- `ArtinAllFieldsLemmas.FreeActionOfMinkowski.free` (`...LevelThreeSubgroup.FreeOfMinkowski:97`): derives `U3Free` (free action of torsion-free level-$3$ congruence arithmetic subgroups) from `MinkowskiLevelThreeTorsionFree` ($g \in \mathrm{GL}_N(\mathbb{Z})$, $g^m = 1$, $g \equiv 1 \pmod 3 \implies g = 1$).

**Links.**
- *Imports out (edges):* `T465 AllFieldsProofs.Statements` (9), `T130 AllFieldsProofs.LFunctions` (5), `T103 SolubleLayers.ZetaCocycles` (5), `T281 AllFieldsProofs.HomologicalAlgebra` (5), `T048` (3), `Mathlib` (2), `T087`, `T132` (1 each).
- *Imported by (edges):* `T130 AllFieldsProofs.LFunctions` (16), `T495` (6), `T281` (5), `T423` (5), `T439` (3), `T491` (1).
- *Declaration reach:* 178 / 186 declarations reached from Exit EF (`25 / 25` modules).

**Results fed.** Backs `T130` (`LFunctions`) and `T281` (`HomologicalAlgebra`) $\to$ `T491`/`T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T439 `ArtinConjecture.AllFieldsProofs.ClassFieldTheory` (52 files, 2,265 lines, 152 declarations)

**What it builds.** Characterizes Deligne criticality, infinity-type weight uniqueness, and algebraicity of $p$-adic avatars for algebraic Hecke characters (`AutomorphicRepresentationsGL.Hecke K`) over extensions $K$ of an imaginary quadratic field $E$, together with local Artin map compatibility and the local norm-index input for `T130` (`AlgebraicHeckeCharacters` 1,601 lines, `LocalArtinMap` 353 lines, `IdeleNorms` 311 lines).

**Main objects.**
- `ArtinAllFieldsLemmas.PadicHeckeCharacter₂.fin` (`ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.PadicAvatar:12`): finite-idele restriction $\eta_{\mathrm{fin}} : (\mathbb{A}_K^\infty)^\times \to \mathbb{C}^\times$ of a Hecke character $\eta$, paired with `Z.sm ι χ k` (`T434`) to extract its locally constant smooth part after twisting by $\prod_{\sigma : K \hookrightarrow \mathbb{C}} \iota(\sigma(x)^{-k(\sigma)})$ on principal ideles. *Comparison:* Weil's type-$A_0$ algebraic Hecke character and its $p$-adic Galois/idelic avatar.

**Main theorems.**
- `ArtinAllFieldsProofs.Z.G.critIffAll_holds`, `wtUniqueAll_holds`, and `algOfEqAll_holds` (`ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.Criticality:59`, `...WeightUniqueness:6`, `...Algebraicity:8`): prove for all primes $p$ that (1) a rank-one form $\pi'$ of weight $k : \mathrm{Hom}(K, \mathbb{C}) \to \mathbb{Z}$ over $K \ge E$ is critical relative to a CM type $\Phi(E, \iota_E, K)$ (`Form.Critical`) iff $k(\sigma) \ge 1$ on $\Phi$ and $k(\sigma) \le 0$ off $\Phi$ (`CritIffAll`, Katz's CM criticality range), (2) the infinity-type weight $k$ of a $p$-adic Hecke avatar $\chi$ is uniquely determined (`WtUniqueAll`, via Dirichlet unit independence), and (3) agreeing on finite ideles with an avatar of weight $k$ forces $\eta_{\mathrm{fin}}$ to be algebraic of infinity-type $k$ (`AlgOfEqAll`).

**Links.**
- *Imports out (edges):* `T103 SolubleLayers.ZetaCocycles` (43), `T130 AllFieldsProofs.LFunctions` (38), `Mathlib` (8), `T135` (4), `T434` (3), `T070`, `T087` (2 each), `T116` (1).
- *Imported by (edges):* `T130 AllFieldsProofs.LFunctions` (41), `T491 AllFields.RankOne` (17), `T335 AllFields.Assembly` (4).
- *Declaration reach:* 115 / 152 declarations reached from Exit EF (`44 / 52` modules).

**Results fed.** Directly feeds `T130` and `T491` (`AllFields.RankOne`) $\to$ `T081`/`T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T465 `ArtinConjecture.AllFieldsProofs.Statements` (39 files, 1,710 lines, 265 declarations)

**What it builds.** Defines the shared modular interface propositions (`HeadTransfer`, `HeadTateGlobalOf`, `ThetaMeasureAssembly`, `HeadSignedDomain`, `HeadData`, `HeadPt`, `HeadCfg`, `HeadUnit`, `HeadFourierInv`, `H1CardLowerBound`, `H1CardUpperBound`) that decouple the rank-one Katz measure construction, Sczech–Katz cocycle transfer, and local Tate Euler-characteristic subproofs across `T130`, `T377`, `T423`, `T434`, `T478`, and `T495` (`KatzMeasureConstruction` 440 lines, `KatzCocycleTransfer` 308 lines, `MainTheorem` 303 lines, `SatoTate` 294 lines, `LocalEulerCharacteristic` 270 lines, `KatzMeasureRankOne` 95 lines).

**Main objects.**
- `ArtinAllFieldsProofs.Z.X.HeadTransfer` and `ThetaMeasureAssembly` (`ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.Transfer:18`, `...KatzMeasureConstruction.Assembly:18`): multi-implication assembly types reducing `HeadCocycle1` (transfer of the Sczech–Kronecker theta cocycle of `T103` to subfield coordinates) and `InterpolatingMeasureOfCocycle` (evaluation of the resulting Witt-valued measure against global Tate integrals via a signed Shintani-cone fundamental domain) to the individual head clauses proved in `T130`, `T423`, `T434`, `T478`, and `T495`. *Comparison:* internal proof-architecture interface (analogous to `T098` for `GaloisFields`, at the scale of the Katz measure subsystem).
- `ArtinAllFieldsProofs.Z.X.IsSignedDomain` (`...KatzMeasureConstruction.SignedFundamentalDomain:15`): asserts that for a CM type $\Phi \subset \mathrm{Hom}(K, \mathbb{C})$, $n$ units $u : \mathrm{Fin}\,n \to K^\times$, and a sign $\varepsilon \in \{\pm 1\}$, for Lebesgue-almost-every positive vector $h \in \mathbb{R}_{>0}^\Phi$, the signed sum over $\gamma \in \langle u_0, \dots, u_{n-1} \rangle$ and $\pi \in S_n$ of $\mathrm{sgn}(\pi)\, \mathrm{sgn}(\det M_\pi) \cdot \mathbf{1}\bigl((|\sigma(\gamma)|^2 h_\sigma)_\sigma \in \mathbb{R}_{>0}\text{-cone}(M_\pi)\bigr)$ equals $\varepsilon$. *Comparison:* Colmez (1993) / Shintani signed simplicial-cone fundamental domain for the action of totally complex unit groups on $\mathbb{R}_{>0}^\Phi$.

**Main theorems.**
- Pure specification/definition topic (`0` standalone theorem proofs in root modules; its propositions are discharged by `head*_holds` theorems across `T130`, `T377`, `T423`, `T434`, `T478`, and `T495`).

**Links.**
- *Imports out (edges):* `T130 AllFieldsProofs.LFunctions` (18), `Mathlib` (17), `T087` (5), `T103` (4), `T119` (2), `T146`, `T063`, `T279` (1 each).
- *Imported by (edges):* `T130 AllFieldsProofs.LFunctions` (54), `T377` (13), `T434` (9), `T423` (4), `T479` (4), `T495` (3), `T478` (1).
- *Declaration reach:* 100 / 265 declarations reached from Exit EF (`34 / 39` modules; note that the 294-line `SatoTate` subfolder contains auxiliary statements unreached by `EF.heads`).

**Results fed.** Connects `T423`/`T434`/`T478`/`T495` into `T130` $\to$ `T491` $\to$ `T081`/`T011` and `T377` into `T109` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T478 `ArtinConjecture.AllFieldsProofs.NumberFields` (6 files, 1,347 lines, 84 declarations)

**What it builds.** Proves Colmez's signed simplicial-cone fundamental-domain theorem (`HeadSignedDomain`) for free rank-$n$ subgroups of $\mathcal{O}_K^\times$ in totally complex extensions $K/E$ of degree $2(n+1)$ (`SignedFundamentalDomain` 1,347 lines).

**Main objects.**
- `ArtinAllFieldsLemmas.SignedFundamentalDomain.pos` (`ArtinConjecture.AllFieldsProofs.NumberFields.SignedFundamentalDomain.LimitAtZero:23`): the open positive orthant $\{x \in \mathbb{R}^{n+1} \mid \forall j,\; x_j > 0\}$ on which the ordered permutation cones $M_\pi = \bigl(|\sigma_j(\prod_{i < k} u_{\pi(i)})|^2\bigr)_{k,j}$ tile the $\langle u \rangle$-action up to a measure-zero hyperplane boundary with constant topological degree $\varepsilon \in \{\pm 1\}$. *Comparison:* Colmez's 1993 *Annals* Lemma 2.1 / Shintani cone triangulation for totally complex fields (avoiding the obstruction that non-signed disjoint Shintani cones require choosing rational rays when complex places coalesce).

**Main theorems.**
- `ArtinAllFieldsLemmas.SignedFundamentalDomain.indep_log` (`ArtinConjecture.AllFieldsProofs.NumberFields.SignedFundamentalDomain.Main:12`): for any multiplicatively $\mathbb{Z}$-independent tuple $v : \mathrm{Fin}\,n \to \mathcal{O}_K^\times$, their logarithmic embeddings $\mathrm{logEmbedding}_K(v_i)$ are $\mathbb{R}$-linearly independent (deduced from Dirichlet's unit lattice discreteness `Real.finrank_eq_int_finrank_of_discrete`).
- `ArtinAllFieldsProofs.Z.X.headSignedDomain_holds` (`...SignedFundamentalDomain.Main:151`): proves `HeadSignedDomain` unconditionally: for every standard CM base $(E, \iota_E)$, finite extension $K/E$ with $|\Phi(E, \iota_E, K)| = n + 1$, and multiplicatively independent integral units $u : \mathrm{Fin}\,n \to K^\times$, there exists $\varepsilon \in \mathbb{Z}^\times = \{\pm 1\}$ satisfying `IsSignedDomain (Φ E ιE K) u ε`.

**Links.**
- *Imports out (edges):* `T130 AllFieldsProofs.LFunctions` (1), `Mathlib` (1), `T465 AllFieldsProofs.Statements` (1).
- *Imported by (edges):* `T130 AllFieldsProofs.LFunctions` (1).
- *Declaration reach:* 84 / 84 declarations reached from Exit EF (`6 / 6` modules — 100%).

**Results fed.** Discharges `HeadSignedDomain` in `T130` (`LFunctions`) $\to$ `T491` $\to$ `T081`/`T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T479 `ArtinConjecture.AllFieldsProofs.GaloisRepresentations` (21 files, 1,318 lines, 104 declarations)

**What it builds.** Proves that an irreducible $N$-dimensional $\overline{\mathbb{Q}}_p$-Galois representation $r$ over a number field $K$ whose Frobenius eigenvalues satisfy exterior-power relations against regular algebraic Hecke characters has balanced archimedean weight $w \in \mathbb{R}$, combining Chebotarev density propagation of eigenvalue-product relations from Frobenius elements to all of $G_K$, finite-order quotient arguments on $\psi^{Nm} = (\det r)^{am}$, and Archimedean purity $|{\chi_v(\varpi_v)}| = q_v^s$ of algebraic Hecke characters (`BalancedRepresentations` 1,079 lines, `LocalConditions` 121 lines, `SymmetricPowers` 72 lines, `SymmetricPower` 46 lines).

**Main objects.**
- `ArtinAllFieldsProofs.P3_11.GaloisCharChebotarev` and `GaloisCharFiniteOrder` (`ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.RelativeCharacterStatements:26, 29`): `GaloisCharChebotarev` asserts that if the $a$-fold eigenvalue product relation `EigProdK r ψ a` holds at Frobenius elements for cofinitely many primes (`FrobRel K r ψ a`), it holds for every $g \in G_K$; `GaloisCharFiniteOrder` deduces for irreducible $r$ that $\exists m > 0$ with $\psi(g)^{Nm} = \det(r(g))^{am}$ for all $g \in G_K$. *Comparison:* standard algebraic-envelope / Schur-determinant argument extracting purity weight of exterior-power character twists from $\det r$.

**Main theorems.**
- `ArtinAllFieldsProofs.P3_11.galoisCharChebotarev_holds`, `galoisCharFiniteOrder_holds`, and `balancedOfPadicAvatars_holds` (`ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.RelativeChebotarevEigenvalues:70`, `...DeterminantPower:4`, `...PureCharacterWeight:22`): prove all three clauses unconditionally, using `HeckeAvatarWeights.pure` (`...HeckeCharacterAvatar:34`: every Hecke character $\chi$ of $K$ has a real purity exponent $s \in \mathbb{R}$ with $|\chi_v(\varpi_v)| = q_v^s$ at all finite places $v$).

**Links.**
- *Imports out (edges):* `Mathlib` (9), `T007 Functoriality.SmallRank.GaloisRepresentations` (8), `T465` (4), `T001` (3), `T132`, `T061`, `T264` (2 each), `T015` (1).
- *Imported by (edges):* `T232 AllFields.Lifts` (5), `T052 AllFieldsProofs.EveryField` (2), `T264`, `T388`, `T439` (1 each).
- *Declaration reach:* 57 / 104 declarations reached from Exit EF (`13 / 21` modules).

**Results fed.** Supplies balanced-weight recognition for Galois lifts in `T232`, `T052`, and `T264` $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T495 `ArtinConjecture.AllFieldsProofs.HarmonicAnalysis` (6 files, 989 lines, 100 declarations)

**What it builds.** Proves Tate's non-archimedean additive Fourier inversion formula $\widehat{\widehat{\varphi}}(x) = \varphi(-x)$ on locally constant compactly supported functions $\varphi : K_w \to \mathbb{C}$ normalized by the self-dual different-ideal factor $(\mathrm{N}\mathfrak{p}_w)^{-\delta_w/2}$, together with box-indicator Fourier factorization (`LocalFourierInversion` 523 lines, `SchwartzBoxes` 466 lines).

**Main objects.**
- `ArtinAllFieldsLemmas.LocalFourierInversion.chi` and `delta` (`ArtinConjecture.AllFieldsProofs.HarmonicAnalysis.LocalFourierInversion.AdditiveCharacter:51, 109`): the canonical local additive character $\chi_w : K_w \to \mathbb{C}^\times$ factoring through $\mathrm{Tr}_{K_w/\mathbb{Q}_p} : K_w \to \mathbb{Q}_p \to \mathbb{Q}_p/\mathbb{Z}_p \hookrightarrow \mathbb{C}^\times$, and its conductor exponent $\delta_w := v_w(\mathfrak{D}_{K/\mathbb{Q}}) \in \mathbb{N}$ (valuation of the global Dedekind different ideal `differentIdeal ℤ (𝓞 K)`). *Comparison:* Tate's 1950 thesis §2.2 canonical additive character and self-dual Haar normalization on $K_w$.

**Main theorems.**
- `ArtinAllFieldsLemmas.LocalFourierInversion.selfDual_sq`, `inversion`, and `ArtinAllFieldsProofs.Z.X.headFourierInv_holds` (`ArtinConjecture.AllFieldsProofs.HarmonicAnalysis.LocalFourierInversion.Main:32, 44, 103`): prove $(\mathrm{selfDual}_{\{w\}})^2 \cdot (\mathrm{N}w)^{\delta_w} = 1$ and $\mathcal{F}_w(\mathcal{F}_w(\varphi))(x) = \varphi(-x)$ for every local Schwartz function $\varphi$ on $K_w$, discharging `HeadFourierInv`.

**Links.**
- *Imports out (edges):* `T434 AllFieldsProofs.Adeles` (6), `T103` (3), `T465` (3), `T130` (1), `T087` (1).
- *Imported by (edges):* `T130 AllFieldsProofs.LFunctions` (6).
- *Declaration reach:* 98 / 100 declarations reached from Exit EF (`6 / 6` modules).

**Results fed.** Discharges `HeadFourierInv` in Tate's local functional equation inside `T130` (`LFunctions`) $\to$ `T491` $\to$ `T081`/`T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T496 `ArtinConjecture.AllFieldsProofs.PadicGroups` (11 files, 985 lines, 61 declarations)

**What it builds.** Verifies the Iwahori–triangular decomposition group axioms (`IwahoriGroupHypotheses`, `P2DataH`) for depth-$p^b$ adelic congruence subgroups $(N_p, T_1, J, J_m, t)$ of $\mathrm{GL}_N(\mathbb{A}_E^\infty)$ with contracting diagonal matrix $t_w = \mathrm{diag}(p, p^2, \dots, p^N)$ at $w \mid p$, and proves asymptotic surjectivity on group homology of the compactly supported Schwartz lifting maps `SchwartzLifting.e` for finite coefficient modules (`TriangularLevelData` 631 lines, `SchwartzFunctions` 354 lines).

**Main objects.**
- `ArtinAllFieldsProofs.P3_11.GLIwahoriLevelData.IsDiagPowersAtP` and `P2DataH` (`ArtinConjecture.AllFieldsProofs.PadicGroups.TriangularLevelData.Defs:20, 26`): `IsDiagPowersAtP p t` specifies the adelic element $t \in \mathrm{GL}_N(\mathbb{A}_E^\infty)$ equal to $\mathrm{diag}(p^1, p^2, \dots, p^N)$ at every place $w \mid p$ and $1$ away from $p$; `P2DataH` asserts $T_1 \le J$, $J_m \le J$, and `SchwartzLifting.IwahoriGroupHypotheses Np J Jm T₁ t` (conjugation by $t$ contracts upper unipotents $N_p$ into $J$ and expands lower unipotent congruence $J_m$). *Comparison:* Casselman / Bushnell–Kutzko Iwahori factorization $(J \cap N^-) T_1 (J \cap N^+) = J$ with uniformizer contraction element $t$.

**Main theorems.**
- `ArtinAllFieldsProofs.P3_11.p2DataH_holds` (`ArtinConjecture.AllFieldsProofs.PadicGroups.TriangularLevelData.Main:102`): proves `P2DataH` unconditionally for all number fields $E$, $N > 0$, primes $p$, and congruence depths $b > 0$.
- `ArtinAllFieldsLemmas.SchwartzFiniteModule.lift_ev` (`...SchwartzFunctions.FiniteModule:29`): for any finite $O$-module $M$ and homology class $x \in H_k(\Gamma, \mathrm{SchwartzModule.rho}(M, N, J_0, \lambda))$, proves that for all sufficiently large $t$-contraction powers $l \gg 0$, $x$ lies in the image of $H_k(\Gamma, \mathrm{leftTranslationRep}_4(M, J, \sigma))$ under `SchwartzLifting.e N J t l ell`.

**Links.**
- *Imports out (edges):* `T346 AllFieldsProofs.HeckeAlgebras` (4), `T154 Functoriality.SmallRank.GroupTheory` (2), `Mathlib` (1), `T264` (1).
- *Imported by (edges):* `T346 AllFieldsProofs.HeckeAlgebras` (3), `T388 AllFieldsProofs.RepresentationTheory` (3), `T232 AllFields.Lifts` (2), `T052` (1).
- *Declaration reach:* 19 / 61 declarations reached from Exit EF (`5 / 11` modules).

**Results fed.** Supplies `P2DataH` and `TotallyComplexStatement` (`P2LinkH2`, `Prop2bJoin2`) to `T346`, `T388`, and `T232` $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T497 `ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions` (9 files, 982 lines, 64 declarations)

**What it builds.** Proves Serre's homological characterization of regular local rings: any Noetherian local ring $A$ whose residue field $k = A/\mathfrak{m}_A$ admits a finite free resolution of finite length $n$ is a regular local ring (`IsRegularLocalRing A`), together with syzygy ascent of finite free resolutions modulo a regular element $x \in \mathfrak{m}_A \setminus \mathfrak{m}_A^2$.

**Main objects.**
- `ArtinAllFieldsProofs.HomStack.HasFiniteFreeResolution₂` (`ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.Defs:49`, recursive kernel induction via `FiniteFreeResolutionAux`): an $A$-module $M$ has a finite free resolution of length $\le n$ if $n = 0$ and $M$ is finite free, or $n = m + 1$ and there exists a surjection $A^r \twoheadrightarrow M$ whose kernel has a finite free resolution of length $\le m$. *Comparison:* standard bounded finite free resolution ($\mathrm{pd}_A(M) \le n$ over local rings, avoiding Mathlib universe polymorphism pitfalls on `ProjectiveResolution` by inductive syzygies on `Fin r → A`).

**Main theorems.**
- `ArtinAllFieldsProofs.HomStack.serre` (`ArtinConjecture.AllFieldsProofs.FiniteFreeResolutions.SerreCriterion:32`): for any Noetherian local ring $A$, `HasFiniteFreeResolution₂ A (ResidueField A) n → IsRegularLocalRing A`, proved by induction on $n$: when $\mathfrak{m}_A \neq 0$, depth-$0$ ($\mathfrak{m}_A \in \mathrm{Ass}(A)$) forces $k$ free so $\mathfrak{m}_A = 0$, while otherwise choosing an $A$-regular element $x \in \mathfrak{m}_A \setminus \mathfrak{m}_A^2$ splits $k_{A/(x)}$ as a direct summand of $\mathfrak{m}_A / x \mathfrak{m}_A$ (`split`), reducing from $n + 1$ on $A$ to $n$ on $A/(x)$.
- `ArtinAllFieldsProofs.HomStack.global` (`...GlobalBound:8`): if $x \in \mathfrak{m}_A$ is $A$-regular and every finitely generated $A/(x)$-module has a finite free resolution of length $\le n$, then every finitely generated $A$-module has a finite free resolution of length $\le n + 1$ (giving the converse direction of Auslander–Buchsbaum–Serre).

**Links.**
- *Imports out (edges):* `Mathlib` (3).
- *Imported by (edges):* `T367 AllFieldsProofs.RigidSpaces` (6).
- *Declaration reach:* 57 / 64 declarations reached from Exit EF (`9 / 9` modules).

**Results fed.** Directly backs `T367` $\to$ `T322` (`AllFields.RigidSpaces`) $\to$ `T125`/`T108`/`T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T502 `ArtinConjecture.AllFieldsProofs.GammaSpaces` (8 files, 906 lines, 60 declarations)

**What it builds.** Proves the Brown cylinder/calculus-of-fractions localization relations and homotopy-pushout universal properties for diagrams of Segal $\Gamma$-spaces $I \to \mathrm{GSp}$ localized at mod-$p$ stable homology equivalences (`BrownLocalization` 380 lines, `GammaSpaceHomotopyCategory` 271 lines, `MappingCylinder` 183 lines, `StableWeakPullback` 72 lines).

**Main objects.**
- `ArtinAllFieldsProofs.BrownLocalizationEquality.Rel` and `IsTrivialCofibration` (`ArtinConjecture.AllFieldsProofs.GammaSpaces.BrownLocalization.EqualityInLocalization:30, 95`): left-homotopy cylinder equivalence relation `Rel W f g` between morphisms $f, g : X \to Y$ relative to weak equivalences $W = \mathrm{stableHomologyEquivalences}(p, I)$ and monomorphisms (`Mono`), proved reflexive, symmetric, and transitive under Brown's cofibration axioms `Hyp W`. *Comparison:* K. S. Brown's 1973 *Trans. AMS* homotopy calculus for categories of fibrant/cofibrant objects (dualized to cofibrations = monomorphisms of $\Gamma$-space diagrams).

**Main theorems.**
- `ArtinAllFieldsProofs.BrownLocalizationEquality.weakEquiv_of_isPushout` (`ArtinConjecture.AllFieldsProofs.GammaSpaces.BrownLocalization.GammaSpacePushout:10`): cobase-change of a monomorphism $f : A \rightarrowtail B$ that is a mod-$p$ stable homology equivalence along any morphism $g : A \to X$ in $I \to \mathrm{GSp}$ is again a mod-$p$ stable homology equivalence (left properness / gluing lemma for $\Gamma$-spaces).
- `ArtinAllFieldsProofs.GammaSpaceWeakPushout.exists_desc_of` (`...GammaSpaceHomotopyCategory.WeakPushout:11`): given mapping-cylinder factorizations, Brown equality characterization, and right roof calculus, proves that every pushout square in $I \to \mathrm{GSp}$ along a monomorphism $f : A \rightarrowtail B$ maps to a weak pushout (`∃ e, u ≫ e = b ∧ v ≫ e = c`) in `HomotopyCategoryOfSpectra p I`.

**Links.**
- *Imports out (edges):* `T123 AllFields.GammaSpaces` (7), `Mathlib` (1).
- *Imported by (edges):* `T123 AllFields.GammaSpaces` (7).
- *Declaration reach:* 57 / 60 declarations reached from Exit EF (`7 / 8` modules).

**Results fed.** Directly backs `T123` (`AllFields.GammaSpaces`) $\to$ `T108`/`T149`/`T335` $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T553 `ArtinConjecture.AllFieldsProofs.InvariantLine` (1 file, 236 lines, 12 declarations)

**What it builds.** Proves local Galois-conjugation and Hodge–Tate weight identities for $p$-adic characters restricted to the open index-$2$ subgroup $H = G_{\mathbb{Q}_{p^2}} \le G_{\mathbb{Q}_p}$ fixing the unramified quadratic extension $\mathbb{Q}_{p^2} = \mathbb{Q}_p(\mu_{p^2-1})$, together with $B_{\mathrm{dR}}$-leading-term additivity.

**Main objects.**
- Unramified quadratic fixing subgroup `(IntermediateField.adjoin ℚ_[p] {x : Qp p | x ^ (p ^ 2 - 1) = 1}).fixingSubgroup` (`ArtinConjecture.AllFieldsProofs.InvariantLine.InvariantLine:18, 34`): open normal index-$2$ subgroup $H \trianglelefteq \Gamma_p = G_{\mathbb{Q}_p}$, characterized by `ArtinSoluble.P.Over 2 g 0` (even Frobenius degree mod $2$). *Comparison:* standard open subgroup $G_{\mathbb{Q}_{p^2}} \le G_{\mathbb{Q}_p}$.

**Main theorems.**
- `ArtinAllFieldsProofs.LocalCharacterWeight.Line.wt_unr` and `eta_facts` (`ArtinConjecture.AllFieldsProofs.InvariantLine.InvariantLine:73, 77`): prove that any continuous character $u : \Gamma_p \to \mathbb{Q}_p^\times$ trivial on inertia ($g \in H,\; \mathrm{Deg}(g,0,0) \implies u(g) = 1$) has Hodge–Tate period weight `ArtinSoluble.P.wt u s = 0` at every embedding $s \in \Gamma_p$, and compute the conjugate-ratio Hodge–Tate weights and $B_{\mathrm{dR}}$ period behavior for a character $\chi$ of Hodge–Tate weights $(-1, 0)$ across the two embeddings of $\mathbb{Q}_{p^2}/\mathbb{Q}_p$ twisted by unramified characters $u, v$.

**Links.**
- *Imports out (edges):* `T222 SolubleLayers.PadicPeriods` (4), `T054 Functoriality.SmallRank.PadicHodgeTheory` (1).
- *Imported by (edges):* `T300 AllFieldsProofs.DeformationComponents` (1).
- *Declaration reach:* 12 / 12 declarations reached from Exit EF (`1 / 1` modules — 100%).

**Results fed.** Feeds rank-two quadratic-base period calculations in `T300` (`DeformationComponents`) $\to$ `T109`/`T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T584 `ArtinConjecture.AllFieldsProofs.MatchingEigensystems` (1 file, 116 lines, 12 declarations)

**What it builds.** Defines the matching structures equating $O$-valued patched-sheet Hecke eigensystems `Sh.Eig` over a CM limit-field realization `Sh.Num F` (embedded via $O \xrightarrow{\mathrm{ie}} \mathbb{C}_p \xrightarrow{\iota} \mathbb{C}$) with Satake parameters, principal-congruence $U_p$-eigenvalues, and Iwahori unit-torus characters of cuspidal automorphic representations $\Pi$ of $\mathrm{GL}_N(\mathbb{A}_{D.K})$ and cohomological eigensystem packages `Data D (N+1)`.

**Main objects.**
- `ArtinAllFieldsProofs.EigensystemMatching.MatchesOn`, `Fits`, and `IsBalancedEigensystemOfWeight` (`ArtinConjecture.AllFieldsProofs.MatchingEigensystems.Defs:12, 30, 59`): `MatchesOn D ι ie V e Pi` requires that (1) at every unramified fixed place $v \in V \setminus S$, the image of the sheet Hecke polynomial `e.hecke v` in $\mathbb{C}[X]$ factors as $\prod_{i=1}^N (1 - \alpha_i X)$ for Satake parameters $\alpha$ of $\Pi_{v_0}$, and (2) at every ramified level place $v \in S$, $\Pi_{v_0}$ contains a nonzero lower-Iwahori-unipotent-invariant vector $y \neq 0$ on which integral diagonal matrices $\mathrm{diag}(t_1, \dots, t_N) \in \mathrm{GL}_N(\mathcal{O}_{K_{v_0}})$ act by $\prod_i (\iota \circ \mathrm{ie})(e.\delta_i(t_i))$; `Fits` matches `e` similarly (with unitary trace-formula $q_v^{N/2}$ normalization) against a cohomological Hecke datum `Data D (N+1)`. *Comparison:* local–global Hecke/Iwahori-diamond eigensystem matching predicate bridging patched $p$-adic sheet points in `AllFields` to complex cohomological cuspidal representations of $\mathrm{GL}_N$.

**Main theorems.**
- Pure definition module (`12` structures/definitions/abbreviations, `0` theorems; consumed by `T052 AllFieldsProofs.EveryField`).

**Links.**
- *Imports out (edges):* `T264 AllFieldsProofs.AutomorphicForms` (2), `T011 AllFields.EveryField` (1).
- *Imported by (edges):* `T052 AllFieldsProofs.EveryField` (1).
- *Declaration reach:* 4 / 12 declarations reached from Exit EF (`1 / 1` modules).

**Results fed.** Imported by `T052` $\to$ `T011` $\to$ Exit EF (23/29 upward trace; 18/26 import closure).

#### T589 `ArtinConjecture.AllFieldsProofs.Assembly` (1 file, 107 lines, 6 declarations)

**What it builds.** Wires the algebraic-module, ordinary-chart, and characteristic-zero Borel–Serre chain-decomposition steps from `T052 AllFieldsProofs.EveryField` and `T281 AllFieldsProofs.HomologicalAlgebra` into the two top-level absence-contrapositive theorems `EfAuto.Step12` and `EfAuto.Step34` imported directly by `T011 AllFields.EveryField`.

**Main objects.**
- `ArtinAllFieldsProofs.EfAuto.Step12` and `Step34` (`ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Statements:123, 130`, proved here): for any odd-rank block setting $D$ ($D.N = 2 D.b + 1$), deep level $S$, local weight $\mathcal{V}'$, crystalline Hodge-weight inertia character tuple $\delta$, and unramified-outside-$p$ integral Galois lift $x : D.K.G \to \mathrm{Mat}_{2b}(\overline{\mathbb{Q}}_p)$, `Step12` proves `AbsentY 𝔫 S ι x → AbsentP V L 𝒱'` on any constant lift $L$ whose Hecke polynomials occur in $\pi_\Psi(V, \mathcal{V}', L)$ (whereas `OccurringLiftIsPresent` gives $\neg \mathrm{AbsentP}$), and `Step34` proves that if $V.\Psi(S, \mathcal{V}', \delta, x, 0)$ holds and $x$ arises from a global $p$-adic representation $r$ over a totally complex number field $K$ that is *not* matched to an isobaric automorphic system (`¬ IsIsobaricSystem (2b+1) 1 Sj (cGal ι K r)`), then `AbsentY 𝔫 S ι x` holds — so contraposing `Step34` + `Step12` + `OccurringLiftIsPresent` yields automorphy (`IsIsobaricSystem`) from nonvanishing of the patched support $V.\Psi$! *Comparison:* the core $R = \mathbb{T}$ / patched-support-implies-classical-automorphy contrapositive bridge of Stage 3.

**Main theorems.**
- `ThetaMeasures.EfAuto.AutomorphyAssembly.step12` and `step34` (`ArtinConjecture.AllFieldsProofs.Assembly.Automorphy.Main:94, 97`): prove `ArtinAllFieldsProofs.EfAuto.Step12` and `Step34` unconditionally from `step1L`, `step2L`, and the `T281` arithmetic homological dimension bounds (`ofInjective_closed`, `ofFiniteIndex_closed`, `rat_closed`, `arith_closed`).

**Links.**
- *Imports out (edges):* `T052 AllFieldsProofs.EveryField` (54), `T281 AllFieldsProofs.HomologicalAlgebra` (10), `T011 AllFields.EveryField` (2).
- *Imported by (edges):* `T011 AllFields.EveryField` (1).
- *Declaration reach:* 6 / 6 declarations reached from Exit EF (`1 / 1` modules — 100%).

**Results fed.** Directly discharges `Step12` and `Step34` in `EveryField.Automorphy` (`T011`) $\to$ Exit EF (23/29 upward trace; 18/26 import closure).
