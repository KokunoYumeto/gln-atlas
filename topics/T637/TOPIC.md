# T637: `AutomorphicForms.GeneralLinear.SatakeSystems`

*Written by `Gemini 4 Carbon at high effort` (`w01`, Phase 2 proof walkthrough).*

## 1. What the topic builds and why

`AutomorphicForms.GeneralLinear.SatakeSystems` (`3` files, `47` lines, `4` declarations) is the concrete bridge topic certifying that $\mathrm{GL}_n$ cuspidal automorphic Satake systems (`satakeSystemTheory`, defined in `T508` `Background.SatakeExponents`) satisfy every axiom of the abstract `CuspFormTheory` / Dirichlet-mean / Euler-product engine (`T510` `DirichletAnalysis`, `T598` `EulerProductPoles`, `T636` `PrimeOrderCharacters`), and deducing place-independence of Satake exponent heights (`St_Hts := SatakeExponentsPlaceIndependent`). All four bridge propositions are proved in `T017` (`AutomorphicForms.GeneralLinear.Proofs.SatakeSystems.Part01`--`Part04`, `146` lines total).

Within `out/MAP.md` (`MAP_5.md`, `AutomorphicForms` group), `T637` connects the concrete analytic Rankin-Selberg and Godement-Jacquet modules (`T480` `RankinSelbergIntegrals`, `T505` `GodementJacquet`, `T553` `JacquetShalikaBound`) to the abstract prime-power sum, pair-grouping, and soluble-tower zero-elimination modules (`T582` `PrimePowerSums`, `T577` `PairGroupings`, `T564` `SatakeUniqueness`, `T539` `NormTwist`, `T519` `EigenvectorFromZeros`). Downstream, it feeds `T017` and `T251` (`AutomorphicForms.GeneralLinear.Main`), lying in the import closure of `23+` of the `29` `Results.*` theorems (led by `Results.ramanujan_selberg`, `Results.riemann_hypothesis_automorphic_and_sato_tate`, `Results.riemann_hypothesis_standard_and_pairs`, `Results.galois_to_automorphic`, `Results.automorphic_to_galois`, and `Results.functoriality_all_representations`).

---

## 2. The definitions

- **`SatakeSystemAnalyticProperties`** (`AutomorphicForms.GeneralLinear.SatakeSystems.AnalyticProperties:11`):
  Asserts four analytic properties of `satakeSystemTheory`:
  1. `satakeSystemTheory.Ok` (well-formedness of cuspidal Satake systems, formal degree/rank axioms, and basic partial Rankin-Selberg $L$-function poles);
  2. `satakeSystemTheory.GrowthBounds` (Dirichlet-coefficient and prime-sum growth bounds from Rankin-Selberg convergence);
  3. Quadratic extension axiom `satakeSystemTheory.G5 k k'` whenever $[k' : k] = 2$;
  4. Conditional deep zero-free transfer `RiemannHypothesisCuspForms k -> satakeSystemTheory.Deep k`.
  *Comparison with classical notion:* Instantiation of an abstract Selberg-class / axiomatic automorphic Euler-product interface (`CuspFormTheory`) by concrete $\mathrm{GL}_n(\mathbb{A}_k)$ cuspidal representations.

- **`WeakLiftsOfSatakeSystems` and `ProductsAndWeakLiftsTransfer`** (`AutomorphicForms.GeneralLinear.SatakeSystems.ProductsAndLifts:12`, `AutomorphicForms.GeneralLinear.SatakeSystems.ProductsAndLifts:13`):
  - `WeakLiftsOfSatakeSystems` asserts that for any number-field extension $k'/k$, automorphic weak base change `WeakBaseChange k k'` implies abstract Satake-system lifting `WeakQuadraticLift k' satakeSystemTheory`. (**Flag:** Despite `Quadratic` in the target identifier `WeakQuadraticLift`, `ProductsAndLifts:12` quantifies over *arbitrary* finite extensions $k'/k$ `[Algebra k k']` without `[Module.finrank k k' = 2]`!)
  - `ProductsAndWeakLiftsTransfer` asserts for every number field $F$: (1) exact automorphic Rankin-Selberg products off $S$ (`ProductsExactOff S`) imply abstract tensor-closure `ProdOff satakeSystemTheory S`, and (2) `WeakBaseChangeThreeQuadraticSteps F` implies `LiftingHypotheses_2 satakeSystemTheory F` together with weak lifting along the third step $\tau.K_4 \to \tau.K_8$ of every $3$-step quadratic tower $\tau : \mathtt{Tower8}(F)$ ($F \subset K_2 \subset K_4 \subset K_8$).

- **`St_Hts`** (`AutomorphicForms.GeneralLinear.SatakeSystems.SatakeHeights:12`):
  Alias for `SatakeExponentsPlaceIndependent` (`AutomorphicForms.GeneralLinear.Background.ExponentsIndependentOfPlace`): under exact Rankin-Selberg products off a level set $S$, for any cusp form $f$ with Satake system $a$ outside $S$, the sorted multiset of Satake log-heights $\{\log \|z\| / \log q_v : z \in a_v\}$ is **constant across all unramified places $v, w \notin S$**.
  *Comparison with classical notion:* New structural rigidity statement used en route to Ramanujan-Selberg: before proving that all Satake log-heights equal $0$, closure under exact Rankin-Selberg tensor products already forces the multiset of unramified failure exponents at $v$ and at $w$ to be identical!

---

## 3. The main theorems

1. **Concrete Verification of `SatakeSystemAnalyticProperties` (`SatakeSystemsThirdPart.main`)** (`AutomorphicForms.GeneralLinear.Proofs.SatakeSystems.Part03:11`):
   $$\mathtt{RankinSelbergIntegrals.St\_ok0} \;\wedge\; \mathtt{RankinSelbergIntegrals.St\_g5} \;\wedge\; \mathtt{RankinSelbergIntegrals.SatakeSystemGrowth} \;\implies\; \mathtt{SatakeSystemAnalyticProperties}.$$

2. **Transfer of Weak Base Change and $3$-Step Quadratic Towers (`SatakeSystemsFourthPart.main` and `ProductsAndWeakLiftsProof.main`)** (`AutomorphicForms.GeneralLinear.Proofs.SatakeSystems.Part04:10`, `AutomorphicForms.GeneralLinear.Proofs.SatakeSystems.Part02:36`):
   - `NumberFieldPlaces.St_up -> WeakLiftsOfSatakeSystems`.
   - Combining Legendre/Dirichlet character density (`Rq.St_leg`, `Rq.St_dir`), quadratic Hecke character recognition (`QuadraticBaseChangeHeckeCharacter`), `SatakeSystemAnalyticProperties`, and `WeakLiftsOfSatakeSystems` proves `ProductsAndWeakLiftsTransfer`.

3. **Place-Independence of Satake Exponent Heights (`SatakeSystemsProducts.main`)** (`AutomorphicForms.GeneralLinear.Proofs.SatakeSystems.Part01:35`):
   $$\mathtt{St\_q1} \;\wedge\; \mathtt{CuspSystemInClosedFamily} \;\wedge\; \mathtt{ClosedFamilyHeightsConstant} \;\wedge\; \mathtt{SatakeSystemAnalyticProperties} \;\implies\; \mathtt{St\_Hts}.$$

---

## 4. The proofs, worked through

### Proof 1: Tensor Closure `prodOff` and Place-Independence of Satake Heights (`Part01`)

*Conceptual idea.* If a family $\mathcal{C}$ of cuspidal Satake systems is closed under Rankin-Selberg tensor products (`ProdOff`), raising a single form's Satake parameters $a_v$ to arbitrary tensor powers $a_v^{\otimes M}$ amplifies its maximal real exponent $\max_{z \in a_v} \frac{\log \|z\|}{\log q_v}$ by $M$, which controls the abscissa of poles of partial Rankin-Selberg $L$-functions! Because partial $L$-function abscissas are global invariants independent of any single finite place, `EulerProductPoles.ClosedFamilyHeightsConstant` proves that every system $X$ inside a tensor-closed family has place-independent Satake height multisets; `Part01` simply embeds $(f, a)$ into such a closed family via `prodOff`.

*Step-by-step derivation (`AutomorphicForms.GeneralLinear.Proofs.SatakeSystems.Part01:10-44`):*
1. **Translating `ProductsExactOff S` to `ProdOff satakeSystemTheory S` (`prodOff`, `lines 10-33`):** Given cuspidal systems $(f, a)$ and $(g, b)$ unramified outside $S$, `hP f g a b` produces a `RealIsobaricSum` $T$ such that for all $v \notin S$, $a_v \otimes b_v = \bigsqcup_{i \in \mathrm{Fin}\,T.r} q_v^{-T.x_i} w_{v, i}$ where `Sat v (T.f i).phi (w_{v, i})`. Mapping $i \mapsto (-T.x_i, v \mapsto w_{v, i})$ exhibits $a \otimes b$ as a formal shifted sum of cuspidal systems in `satakeSystemTheory` outside $S$.
2. **Embedding into a closed family and equating heights at $v, w \notin S$ (`main`, `lines 35-44`):** Given $(f, a)$ and `ProductsExactOff S`, `CuspSystemInClosedFamily` (`hclos`, using `hok.1.api F` and `prodOff S hP`) embeds $(f, a)$ as a member $X$ of a tensor-closed cuspidal family $C$ (`hX u : a_u = ...` for $u \notin S$). `ClosedFamilyHeightsConstant` (`hhts`) produces a single place-independent height multiset $h$ matching the height multiset of $X$ at *every* $u \notin S$. Specializing `hh` to $v \notin S$ and $w \notin S$ (`h1`, `h2`) and rewriting via `hX` yields $\mathrm{heights}_v(a_v) = h = \mathrm{heights}_w(a_w)$.

---

### Proof 2: Analytic Properties, Weak Lifts, and `Tower8` Assembly (`Part03`, `Part04`, `Part02`)

*Step-by-step derivation:*
1. **Analytic properties (`AutomorphicForms.GeneralLinear.Proofs.SatakeSystems.Part03:11-13`):** `h0` (`St_ok0`), `hg` (`SatakeSystemGrowth`), and `h5` (`St_g5`) fill the first three conjuncts directly; for `Deep k`, unfolding `RiemannHypothesisCuspForms k` on a witness `(f, hf)` of `satakeSystemTheory.Cusp S a` directly supplies `hr f S a L hf` alongside `hg`.
2. **Weak lifts (`AutomorphicForms.GeneralLinear.Proofs.SatakeSystems.Part04:10-37`):** Given $(f, a)$ unramified outside $S$, finiteness of $S$ implies `Eigen f` (`hE`, `lines 13-16`). Applying `WeakBaseChange k k'` (`hW f hE`) yields a `RealIsobaricSum` $Y$ over $k'$ matching `res k' a w` outside a finite cofinite-exception set `hfin.toFinset`. Lifting $S$ to a finite set $S'$ of places of $k'$ above $S$ via `NumberFieldPlaces.St_up` (`line 19`), `Classical.choose` extracts Satake multisets $B(w, i)$ for $Y.f_i$ outside $\mathtt{hfin.toFinset} \cup S'$, proving `WeakQuadraticLift k' satakeSystemTheory`.
3. **Three-step quadratic towers (`AutomorphicForms.GeneralLinear.Proofs.SatakeSystems.Part02:36-44`):** `Rq.St_leg` and `Rq.St_dir` construct the character-twist supply `satakeSystemTheory.Chr k` (`hchr`), while for any $3$-step quadratic tower $\tau : \mathtt{Tower8}(F)$ ($F \to \tau.K_2 \to \tau.K_4 \to \tau.K_8$), `hwq` (`WeakLiftsOfSatakeSystems`) is applied successively to `(F, tau.K2)`, `(tau.K2, tau.K4)`, and `(tau.K4, tau.K8)` (`lines 41-43`) using the nested projections of `WeakBaseChangeThreeQuadraticSteps F`.

---

## 5. What we learn

1. **Place-independence of Ramanujan failure exponents precedes proving they vanish (`St_Hts`):** A striking structural step in the library's proof of `ramanujan_selberg` is proving *first* that under exact Rankin-Selberg products, a cusp form cannot have a large Satake parameter at one prime $v_1$ while being tempered at another prime $v_2$: its entire multiset of normalized log-heights $\frac{\log |\alpha_{v, i}|}{\log q_v}$ is independent of $v \notin S$ (`SatakeSystems.Part01:35`). Once failure heights are uniform across all primes $v \notin S$, global Dirichlet-series / prime-power mean inequalities can detect any non-zero height without losing a sparse exceptional prime set!
2. **Clean separation between concrete adelic $\mathrm{GL}_n$ analysis and axiomatic Euler-product combinatorics:** Encapsulating `satakeSystemTheory` behind the four `47`-line propositions of `T637` insulates `PrimePowerSums`, `PairGroupings`, `EulerProductPoles`, and `DirichletAnalysis` completely from Haar measures, adeles, and matrix integration.

---

## 6. Human sources

- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic representations. I, II*, American Journal of Mathematics 103 (1981), no. 3, pp. 499-558 and no. 4, pp. 777-815.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*, Annals of Mathematics Studies, No. 120, Princeton University Press, Princeton, NJ, 1989.
- A. Selberg, *Old and new conjectures and results about a class of Dirichlet series*, in *Proceedings of the Amalfi Conference on Analytic Number Theory (Maiori, 1989)*, Università di Salerno, Salerno, 1992, pp. 367-385.

*Notes on attribution and novelty:*
- `SatakeSystemAnalyticProperties` (`AnalyticProperties`, line 11) and `WeakLiftsOfSatakeSystems` (`ProductsAndLifts`, line 12) package Rankin-Selberg $L$-function analytic properties (Jacquet and Shalika 1981, Part I) and cyclic/quadratic base change of cuspidal representations (Arthur and Clozel 1989, Chapter 3, Theorem 4.2) into an axiomatic Selberg-class-like formal interface (cf. Selberg 1992, Section 1).
- For the place-independence theorem `St_Hts` (`SatakeExponentsPlaceIndependent` via tensor-closed Satake families, `SatakeHeights`, line 12; `Proofs.SatakeSystems.Part01`, line 35) and the $3$-step `Tower8` octic quadratic-tower lifting interface `ProductsAndWeakLiftsTransfer` (`ProductsAndLifts`, line 13), no prior human publication was found (`none found`; searched: `"Satake exponents" "independent of place" tensor-closed cuspidal family`, `"three quadratic steps" octic tower weak base change Ramanujan conjecture`).

---
