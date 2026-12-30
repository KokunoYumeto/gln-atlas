# T597: `AutomorphicForms.GeneralLinear.SolubleTowers`

*Written by `Gemini 4 Carbon at high effort` (`w01`, Phase 2 proof walkthrough).*

## 1. What the topic builds and why

`AutomorphicForms.GeneralLinear.SolubleTowers` (`6` files, `92` lines, `7` declarations) is the statement-interface package governing step-by-step induction along solvable Galois towers of number fields, combination of real-shifted isobaric sums, construction of common level-admissible bad-place sets for finite families of eigenforms, and local Godement--Jacquet rational zeta-integral pole-order identities for automorphic induction and twisted weak base-change lifts. All seven propositions are proved in the companion proof folder `AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas` (`9` files, `370` lines, inside `T017`).

Within `out/MAP.md` (`MAP_5.md`, `AutomorphicForms` group), `T597` sits directly between the single-step weak transfer / prime-degree tower machinery (`T489` `WeakTransferTowers`, `T481` `ProductsFromTransfers`, `T529` `InducedSystems`) and the global field-family synthesis (`T251` `AutomorphicForms.GeneralLinear.Main`, `Background.SolubleTowerFamilies`). In particular, `SolubleExtensionInduction`, `WeakInductionPoleOrderSum`, and `TwistedLiftInductionPoleOrders` provide the exact algebraic and analytic step lemmas allowing automorphic induction, Rankin--Selberg products, and zero-free/temperedness descent to climb arbitrary solvable extensions $K/F$ one prime-degree normal step at a time. Downstream, `T597` lies in the import closure of `23+` of the `29` `Results.*` theorems (including `Results.ramanujan_selberg`, `Results.riemann_hypothesis_automorphic_and_sato_tate`, `Results.galois_to_automorphic`, `Results.automorphic_to_galois`, and `Results.functoriality_all_representations`).

---

## 2. The definitions

- **`CommonBadPlaceSetExists`** (`AutomorphicForms.GeneralLinear.SolubleTowers.BadPlaces:12`):
  Asserts that for every number field $k$, finite index type $\iota$, family of Hecke eigenforms $g : \iota \to \mathtt{Form}(k)$ (`\forall i, Eigen (g i)`), and prescribed finite seed set $B \subset \mathtt{Pl}(k)$, there exists a finite place set $S \subset \mathtt{Pl}(k)$ satisfying `LevelPlaces S` (i.e., $S$ is the exact set of prime divisors of a positive integer $N$ divisible by $\operatorname{disc}(k)$), $B \subseteq S$, and for every $i \in \iota$ an unramified Satake parameter system $a_i$ outside $S$ (`Par (g i) S a_i`).
  *Comparison with classical notion:* Standard finite-bad-place enlargement for finite families of automorphic representations, strengthened so $S$ is cut out by a rational integer $N$ divisible by $\operatorname{disc}(k)$ (`LevelPlaces S`) for global congruence-level and different compatibility.

- **`WeakLiftsDegreeOne`** (`AutomorphicForms.GeneralLinear.SolubleTowers.DegreeOneLifts:10`):
  Asserts that every degree-$1$ extension of number fields $k/F$ (`Module.finrank F k = 1`) admits weak automorphic base change `HasL F k`.
  *Comparison with classical notion:* Base case ($[k:F]=1$, i.e., field isomorphism $F \xrightarrow{\sim} k$ across distinct Lean carrier types `F` and `k`) required by type-polymorphic tower inductions in Lean where $F$ and $k$ need not be syntactically identical types.

- **`WeakInductionPoleOrderSum` and `St_q2`** (`AutomorphicForms.GeneralLinear.SolubleTowers.InductionPoleOrders:11`, `AutomorphicForms.GeneralLinear.SolubleTowers.InductionPoleOrders:14`):
  - `WeakInductionPoleOrderSum` asserts that for any number-field extension $E/F$, finite place $v \in \mathtt{Pl}(F)$, Hecke eigenform $e : \mathtt{Form}(E)$, and real-shifted isobaric sum $Y : \mathtt{RealIsobaricSum}(F)$ that weakly induces $e$ (`IsWeakInduction e Y`), if $e$ has local rational Godement--Jacquet zeta integrals with pole-order counters $o_w : \mathbb{C} \to \mathbb{Z}$ at every place $w \mid v$ of $E$ (`HasRationalZetaIntegral w e (o w)`) and each summand $Y.f_i$ has rational zeta integral with order counter $o'_i : \mathbb{C} \to \mathbb{Z}$ at $v$, then for all $z \in \mathbb{C} \setminus \{0\}$,
    $$\sum_{i \in \mathrm{Fin}(Y.r)} o'_i\!\left(z \, q_v^{Y.x_i}\right) \;=\; \sum_{w \mid v} o_w\!\left(z^{f(w/v)}\right),$$
    where $f(w/v) = \mathtt{w.asIdeal.inertiaDeg}(\mathcal{O}_F)$ is the residue inertia degree.
  - `St_q2` asserts that every quadratic extension $[K : F] = 2$ of number fields is Galois with solvable Galois group $\operatorname{Gal}(K/F)$.
  *Comparison with classical notion:* Local $L$-factor additivity under automorphic induction $L_v(s, \operatorname{Ind}_E^F \pi) = \prod_{w \mid v} L_w(s, \pi)$ expressed via divisor-order functions $o_w$ of rational local Godement--Jacquet zeta integrals in $X = q_v^{-s}$, notably concluded at *arbitrary* (including ramified) places $v$ from a *weak* induction hypothesis (`IsWeakInduction`) that specifies Satake parameters only at almost all places.

- **`ShiftedIsobaricSumsCombine`** (`AutomorphicForms.GeneralLinear.SolubleTowers.IsobaricSums:14`):
  Asserts that given $r$ real-shifted isobaric sums $D_0, \dots, D_{r-1} : \mathtt{RealIsobaricSum}(k)$ and outer real shifts $x : \mathrm{Fin}\,r \to \mathbb{R}$, there exists a combined $Y : \mathtt{RealIsobaricSum}(k)$ whose summands biject with $\bigsqcup_{j=0}^{r-1} \mathrm{Fin}(D_j.r)$ via $(j, i) \leftrightarrow t$ with $Y.f_t = D_j.f_i$ and $Y.x_t = D_j.x_i + x_j$, and whose isobaric Satake multiset at any place $v$ where $D_j$ has parameters $a_j$ is $\sum_{j=0}^{r-1} a_j \cdot q_v^{-x_j}$.
  *Comparison with classical notion:* Associativity of Langlands isobaric direct sums $\boxplus_{j} (\pi_j \otimes |\det|^{-x_j})$ with real exponent shifts.

- **`SolubleExtensionInduction`** (`AutomorphicForms.GeneralLinear.SolubleTowers.SolubleInduction:10`):
  Asserts that for any base number field $F$ and predicate $\mathcal{T}$ on number-field $F$-algebras, if $\mathcal{T}(k)$ holds whenever $[k : F] = 1$ and $\mathcal{T}(k) \implies \mathcal{T}(K)$ along every prime-degree Galois step $k \subset K$ (`[IsGalois k K]`, `(Module.finrank k K).Prime`), then $\mathcal{T}(K)$ holds for every solvable Galois extension $K/F$ (`Group.IsSolvable Gal(K/F)`).
  *Comparison with classical notion:* Standard dévissage of a finite solvable Galois extension into a tower of cyclic prime-degree extensions.

- **`TwistedLiftInductionPoleOrders`** (`AutomorphicForms.GeneralLinear.SolubleTowers.TwistedLiftPoleOrders:9`):
  Asserts the local pole-order projection identity at *every* finite place $v \in \mathtt{Pl}(F)$: let $f : \mathtt{Form}(F)$, let $D : \mathtt{RealIsobaricSum}(E)$ be a unitary (`D.Unitary`, i.e., $D.x_j = 0$) weak base-change lift of $f$ (`WLf f D`), let $\mu : \mathtt{Form}(E)$ have rank-$1$ Satake parameter $\{c(w)\}$ everywhere, let $g_{1,j}$ have Satake parameters $a \cdot c(w)$ wherever $D.f_j$ has parameters $a$, and suppose $Y$ weakly induces $\mu$, $Z_j$ weakly induces $g_{1,j}$, and $W_m$ is a weak Rankin--Selberg product of $Y.f_m$ and $f$ (`IsWeakProduct (Y.f m) f (W m)`). If $o_{Z,j,a}$ and $o_{W,m,i}$ are the local rational zeta-integral pole-order functions at $v$ of $(Z_j).f_a$ and $(W_m).f_i$, then for all $z \neq 0$,
  $$\sum_{j=1}^{D.r} \sum_{a=1}^{Z_j.r} o_{Z,j,a}\!\left(z \, q_v^{(Z_j).x_a}\right) \;=\; \sum_{m=1}^{Y.r} \sum_{i=1}^{W_m.r} o_{W,m,i}\!\left(z \, q_v^{Y.x_m} \, q_v^{(W_m).x_i}\right).$$
  *Comparison with classical notion:* Local $L$-factor avatar at every place $v$ of the Mackey/Frobenius automorphic projection formula $\operatorname{Ind}_E^F(\operatorname{BC}_{E/F}(f) \otimes \mu) \cong \operatorname{Ind}_E^F(\mu) \boxtimes f$, proved assuming only generic (almost-everywhere) weak lift, weak induction, and weak product hypotheses.

---

## 3. The main theorems

1. **Solvable Galois Tower Induction and Quadratic Base Case (`SolubleTowerLemma.main` and `SolubleTowerSecondPart.main`)** (`AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.SolubleTower:6`, `AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.Part02:5`):
   - `SolubleExtensionInduction` holds unconditionally (`SolubleTower:6`).
   - `St_q2` holds unconditionally (`Part02:5`): every extension $K/F$ with $[K:F] = 2$ satisfies `IsGalois F K /\ Group.IsSolvable Gal(K/F)`.

2. **Degree-One Lifts, Shifted Isobaric Sums, and Common `LevelPlaces` Bad Sets (`DegreeOneWeakLiftProof.main`, `ShiftedIsobaricSumProof.main`, and `SolubleTowerThirdPart.main`)** (`AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.Part05:11`, `AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.Part04:11`, `AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.Part03:10`):
   - `NumberFieldPlaces.St_up -> WeakLiftsDegreeOne` (`Part05:11`).
   - `ShiftedIsobaricSumsCombine` holds unconditionally (`Part04:11`).
   - `NumberFieldPlaces.St_q3 -> CommonBadPlaceSetExists` (`Part03:10`).

3. **Exact Local Pole-Order Additivity for Weak Automorphic Induction (`SolubleTowerInduction.main`)** (`AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.TowerInduction:11`):
   $$\begin{aligned}
   &\mathtt{St\_q1} \wedge \mathtt{St\_up} \wedge \mathtt{St\_cS} \wedge \mathtt{St\_o0} \wedge \mathtt{St\_o4} \wedge \mathtt{TwistsSeparatePlaces} \\
   &\quad \wedge \mathtt{UnramifiedCharacterLiftsExist} \wedge \mathtt{PlacesOverPrimeDegreesMultiply} \wedge \mathtt{TwistedWeakInductionPoleOrder} \\
   &\implies \mathtt{WeakInductionPoleOrderSum}.
   \end{aligned}$$

4. **Exact Local Pole-Order Projection Formula for Twisted Lifts (`TwistedLiftPoleOrdersProof.main`)** (`AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.Part01:22`):
   $$\mathtt{St\_up} \wedge \mathtt{SatakeParametersUnique}_2 \wedge \mathtt{InducedParameterProjectionFormula} \wedge \mathtt{EqualIsobaricSumsPoleOrders} \implies \mathtt{TwistedLiftInductionPoleOrders}.$$

---

## 4. The proofs, worked through

### Proof 1: Solvable Tower Dévissage, Quadratic Solvability, Degree-One Lifts, Isobaric Flattening, and `LevelPlaces` Construction (`SolubleTower`, `Part02`, `Part05`, `Part04`, `Part03`)

*Step-by-step derivation:*
1. **Solvable tower induction (`AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.SolubleTower:6-39`):** We prove by strong natural-number induction on $n = [K : k] \neq 1$ (`lines 11-34`) that $\mathcal{T}(k) \implies \mathcal{T}(K)$ for any solvable Galois extension $K/k$ over $F$. Since $n = |\operatorname{Gal}(K/k)| \neq 1$, $\operatorname{Gal}(K/k)$ is nontrivial (`lines 15-18`). By `SolubleNormalSubgroups.ex_norm` (`line 19`), $\operatorname{Gal}(K/k)$ contains a normal subgroup $N \trianglelefteq \operatorname{Gal}(K/k)$ of prime index $p_N = [\operatorname{Gal}(K/k) : N]$. Setting $M = K^N$ (`IntermediateField.fixedField N`, `line 20`), Galois theory gives `IsGalois k M` (`line 21`) and $[M : k] = [\operatorname{Gal}(K/k) : N] = p_N$ (`lines 22-25`), so the prime-step hypothesis `hP` lifts $\mathcal{T}(k)$ to $\mathcal{T}(M)$. If $[K : M] = 1$, $p_N = [K : k]$ directly gives $\mathcal{T}(K)$ via `hP k K` (`lines 27-29`); otherwise $[K : M] = n / p_N < n$ (`lines 31-32`, since $p_N \ge 2$) and $\operatorname{Gal}(K/M) \cong N$ is solvable (`lines 33-34`), so the induction hypothesis `ih` transfers $\mathcal{T}(M)$ to $\mathcal{T}(K)$. Starting at $k = F$ via `h1 F` (`lines 35-39`) yields $\mathcal{T}(K)$.
2. **Quadratic extensions (`AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.Part02:5-11`):** In characteristic $0$, `[K : F] = 2` instantiates `Algebra.IsQuadraticExtension F K`, providing `IsGalois F K` and commutativity of $\operatorname{Gal}(K/F)$, hence `Group.isSolvable_of_comm`.
3. **Degree-one weak lifts (`AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.Part05:11-32`):** Given $f$ with cofinite Satake locus outside `hfin.toFinset`, `St_up` lifts `hfin.toFinset` to a finite set $S' \subset \mathtt{Pl}(k)$ (`line 14`), `InducedSystems.s_DegreeOneExtensions_St_iso` (`line 24`) transports the cuspidal Satake system $(f, a)$ across the degree-$1$ isomorphism $F \to k$ to a cusp form $e$ on $k$, and the $1$-term isobaric sum $\langle 1, e, 0 \rangle$ matches $\operatorname{res}_k(a)(w)$ at every $w \notin S'$ (`lines 25-31`).
4. **Flattening shifted isobaric sums (`AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.Part04:11-42`):** Using `e := finSigmaFinEquiv` to identify $\Sigma_{j \in \mathrm{Fin}\,r} \mathrm{Fin}(D_j.r) \simeq \mathrm{Fin}(\sum_j D_j.r)$, `Y` sets $Y.f_t = D_{j(t)}.f_{i(t)}$ and $Y.x_t = D_{j(t)}.x_{i(t)} + x_{j(t)}$ (`lines 14-15`). Reindexing the multiset sum over $\Sigma_j \mathrm{Fin}(D_j.r)$ (`Fintype.sum_sigma`, `lines 27-31`), distributing `Multiset.mapAddMonoidHom` (`lines 33-36`), and rewriting $q_v^{-(D_j.x_i + x_j)} = q_v^{-D_j.x_i} q_v^{-x_j}$ (`line 41`) establishes `HasIsobaricSatakeParameters`.
5. **Common `LevelPlaces` bad set (`AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.Part03:10-38`):** Since $\iota$ is finite and each $g_i$ is an eigenform, the joint non-Satake set `hfin` is finite (`eventually_all.2 hE`, `lines 12-14`). Setting $W = B \cup \mathtt{hfin.toFinset}$, $M = \prod_{v \in W} \operatorname{absNorm}(v) \neq 0$, and $N = M \cdot |\operatorname{disc}(k)| \neq 0$ (`lines 15-20`), we have $\operatorname{disc}(k) \mid N$ (`lines 21-23`) and $(N : \mathcal{O}_k) \in \mathfrak{p}_v$ for every $v \in W$ (`Ideal.absNorm_mem`, `lines 24-28`). Applying `St_q3` to $(N : \mathcal{O}_k)$ (`line 29`) produces the finite place set $S = \{v \in \mathtt{Pl}(k) : N \in \mathfrak{p}_v\}$, which satisfies `LevelPlaces S`, contains $W \supseteq B$, and leaves every $g_i$ unramified outside $S$ (`lines 30-37`).

---

### Proof 2: Isolating Single-Place Induction Pole Orders by Global Character Twists (`TowerInduction`)

*Conceptual idea.* The hypothesis `IsWeakInduction e Y` only equates the Satake parameters of $Y$ with the induced Satake parameters of $e$ at *almost all* places, saying nothing directly at a chosen (possibly ramified) place $v \in \mathtt{Pl}(F)$. However, the global Godement--Jacquet functional equation (`TwistedWeakInductionPoleOrder`) implies that after twisting by any global Hecke character $\mu$ of $F$ (and $\mu' = \mu \circ \mathrm{Nm}_{E/F}$ of $E$) unramified at the places of residual characteristic $p = \operatorname{char}(k_v)$, the *weighted sum across all places $u \mid p$* of the local pole-order discrepancies $C(u, z^{f_u} / \mu(u))$ vanishes! Choosing a single character base $\kappa$ whose values $\{\kappa(u)\}_{u \in V}$ separate places $u \mid p$ under all powers $\kappa(u)^k$ ($k \in \mathbb{N}$), finite support of each rational-function divisor $C(u, \cdot)$ allows `TwistsSeparatePlaces` to conclude $C(v, z) = 0$ term by term.

*Step-by-step derivation (`AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.TowerInduction:11-72`):*
1. **Residue-characteristic block and separating Hecke characters (`lines 13-20`):** Pick the rational prime $p$ below $v$ (`ex_p v`) and use `St_cS` (`line 14`) to extract the finite $p$-place blocks $V \subset \mathtt{Pl}(F)$ (with $v \in V$, `line 15`) and $V' \subset \mathtt{Pl}(E)$ with degree multipliers `fd`, `fd'`. `UnramifiedCharacterLiftsExist` (`hhk`, `line 16`) produces unit complex numbers $\kappa : \mathtt{Pl}(F) \to \mathbb{C}^\times$ separating places in $V$ together with global Hecke characters $(\mu_k, \mu'_k)$ realizing $\kappa^k$ and its base change on $V, V'$ for every $k \in \mathbb{N}$.
2. **Global completion of local pole-order counters (`lines 21-44`):** Each summand $Y.f_i$ is an eigenform by `InducedEigenforms.eig` (`AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.InducedEigenforms:10`, `line 21`). Using `St_o0` (`lines 22-35`), extend the given order counters $o_w$ ($w \mid v$) and $o'_i$ (at $v$) to all places $w \in \mathtt{Pl}(E)$ and $u \in \mathtt{Pl}(F)$ as `O` and `O'`. Define the local discrepancy at $u \in \mathtt{Pl}(F)$ (`line 40`):
   $$C(u, y) := \sum_{i} O'_i\!\left(u,\; y \, q_u^{Y.x_i}\right) - \sum_{\substack{w \in V' \\ w \mid u}} O\!\left(w,\; y^{f(w/u)}\right).$$
   By `St_o4` (`hasFiniteSupportOffZero_of_hasRationalZetaIntegral`, `line 44`; cf. `SolubleTowerFiniteSupport.finite_support_count_sub` in `AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.FiniteSupport:11`), $\{z \neq 0 : C(u, z) \neq 0\}$ is finite for every $u \in V$.
3. **Vanishing of all $\kappa^k$-twisted place sums and isolation of $v$ (`lines 45-71`):** For every $k \in \mathbb{N}$ and $z \neq 0$, applying `TwistedWeakInductionPoleOrder` (`hin`, `line 50`) to $(\mu_k, \mu'_k)$ and regrouping the $V'$-sum fiberwise over $u \in V$ via `PlacesOverPrimeDegreesMultiply` (`hfd`, `lines 56-60`) yields
   $$\sum_{u \in V} C\!\left(u,\; \frac{z^{\mathrm{fd}(u)}}{\kappa(u)^k}\right) = 0 \qquad (\forall k \in \mathbb{N},\; \forall z \neq 0).$$
   Applying `ComplexPlaces.TwistsSeparatePlaces` (`hsep`, `line 61`) over the infinite exponent set $\mathbb{N}$ forces $C(v, z) = 0$ (`lines 62-71`).

---

### Proof 3: Twisted-Lift Projection Formula at Every Place (`Part01`)

*Step-by-step derivation (`AutomorphicForms.GeneralLinear.Proofs.SolubleTowerLemmas.Part01:9-79`):*
1. **Unramified multiset projection formula (`coreC`, `lines 9-21`):** Fix an unramified place $u \in \mathtt{Pl}(F)$ with fiber $S' = \{w \in \mathtt{Pl}(E) : w \mid u\}$. If $\operatorname{ten}(a^{f(w/u)}, \{c(w)\}) = \sum_j b_j(w)$ as multisets for every $w \mid u$, applying `InducedParameterProjectionFormula` (`hqP`, `line 15`: $\operatorname{ten}(a, \operatorname{ind}_E^F(\{c\}))_u = \operatorname{ind}_E^F(w \mapsto \operatorname{ten}(a^{f(w/u)}, \{c(w)\}))_u$) and commuting $\sum_j$ past the finite fiber sum over $w \in S'$ (`Finset.sum_comm`, `line 18`) yields $\sum_j \operatorname{ind}_E^F(b_j)_u = \operatorname{ten}(a, \operatorname{ind}_E^F(\{c\})_u)$.
2. **Matching generic Satake multisets and transferring to arbitrary $v$ (`main`, `lines 22-78`):** Intersecting the cofinite unramified loci of `WLf f D`, `IsWeakInduction mu Y`, `IsWeakInduction (g1 j) (Z j)`, and `IsWeakProduct (Y.f m) f (W m)` (`filter_upwards`, `lines 33-34`), at every cofinite good place $u \in \mathtt{Pl}(F)$ uniqueness of Satake parameters (`SatakeParametersUnique_2`, `lines 46, 52, 58, 65`) and unitarity $D.x_j = 0$ (`hU j`, `line 48`) verify the hypothesis of `coreC` (`lines 40-52`). Combining `coreC` with bilinearity of $\operatorname{ten}$ across the shifted isobaric expansion of $Y$ and $W_m$ (`TensorSingleton.rhs`, `lines 71-78`) proves that the flattened shifted isobaric families $\{(Z_j.f_a,\; Z_j.x_a)\}_{j,a}$ and $\{(W_m.f_i,\; W_m.x_i + Y.x_m)\}_{m,i}$ have identical Satake multisets at *almost all* places $u \in \mathtt{Pl}(F)$. Finally, `WeakTransferTowers.EqualIsobaricSumsPoleOrders` (`hsm`, `lines 26-32`) converts almost-everywhere Satake equality of two real-shifted isobaric sums into exact equality of their shifted local Godement--Jacquet pole-order sums at the *arbitrary* target place $v$.

---

## 5. What we learn

1. **Global functional equations + separating character powers upgrade "weak" (almost-everywhere) transfers to exact local $L$-factor identities at ramified places (`TowerInduction:11`, `Part01:22`).** Neither `IsWeakInduction` nor `WLf` nor `IsWeakProduct` assumes local Langlands correspondence or local Satake data at ramified places. Instead, once each constituent has a rational local Godement--Jacquet zeta integral (`HasRationalZetaIntegral`) whose poles and zeros have finite support on $\mathbb{C}^\times$, twisting by global Hecke characters $\kappa^k$ ($k \in \mathbb{N}$) isolates any single ramified place $v$ from the global functional equation (`TwistsSeparatePlaces`), recovering exact local pole-order identities for induction and Mackey projection everywhere.
2. **Rational-integer `LevelPlaces` standardization (`Part03:10`).** Rather than carrying arbitrary finite subsets $S \subset \mathtt{Pl}(k)$, taking $N = |\operatorname{disc}(k)| \prod_{v \in W} \operatorname{Nm}(v)$ enlarges any finite bad-place union $W$ in 28 lines to a principal rational-integer divisor set $S = \{v : N \in \mathfrak{p}_v\}$ containing all ramified places of $k/\mathbb{Q}$, aligning bad-place sets with congruence moduli $M$ and the inverse different $D^{-1}$.

---

## 6. Human sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*, Annals of Mathematics Studies, No. 120, Princeton University Press, Princeton, NJ, 1989.
- R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics, Vol. 260, Springer-Verlag, Berlin-New York, 1972.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic representations. I, II*, American Journal of Mathematics 103 (1981), no. 3, pp. 499-558 and no. 4, pp. 777-815.

*Notes on attribution and novelty:*
- Solvable Galois tower induction (`SolubleExtensionInduction`, `SolubleInduction:10`), cyclic/solvable base change and automorphic induction for $\mathrm{GL}_n$, and the projection formula $\operatorname{Ind}_E^F(\operatorname{BC}_{E/F}(\pi) \otimes \chi) \cong \pi \boxtimes \operatorname{Ind}_E^F(\chi)$ (`WeakInductionPoleOrderSum`, `TwistedLiftInductionPoleOrders`) follow the global tower architecture of Arthur and Clozel (1989, Chapter 3, Sections 4-6).
- Local rational zeta-integral order counters (`HasRationalZetaIntegral`) and their global functional-equation comparison follow Godement and Jacquet (1972, Chapter I, Theorem 3.3 and Chapter II, Theorem 13.8) together with unramified Satake determination of isobaric sums (Jacquet and Shalika 1981, Part II). Isolating single-place divisor orders of weak real-shifted isobaric inductions via $\kappa^k$-power character separation (`SolubleTowerInduction.main` in `TowerInduction:11`) is a self-contained trace-formula-free formal device tailored to `RealIsobaricSum`.

---
