# T586: `AutomorphicForms.GeneralLinear.WhittakerRays`

*Written by `Gemini 4 Carbon at high effort` (`w01`, Phase 2 proof walkthrough).*

## 1. What the topic builds and why

`AutomorphicForms.GeneralLinear.WhittakerRays` (`2` files, `113` lines, `36` declarations) defines cuspidal equivalence classes, local Whittaker rays at arbitrary (ramified or unramified) finite places $v$ of a number field $k$, and rational local Godement-Jacquet order functions $o : \mathbb{C} \to \mathbb{Z}$, and states the complete local non-archimedean exponent, pole-matching, and Rankin-Selberg multiplicativity package (`St_half`, `St_o0`--`St_o4`, `St_mul`, `TotallyRealWhittakerExponentBound`, `IwahoriExponentsMultiply`) proved in `T017` (`AutomorphicForms.GeneralLinear.Proofs.WhittakerRays.*` and `Proofs.WhittakerExponentBound.*`).

Within `out/MAP.md` (`MAP_5.md`, `AutomorphicForms` group), `T586` bridges unramified Satake parameters (`T505` `GodementJacquet`) to ramified finite-place temperedness (`T619` `BoundedCoefficients`, `T653` `FiniteTemperedness`, `T512` `TemperedEverywhere`):
- At an unramified place $v$, the Satake parameters $z \in b_v$ are Whittaker rays (`St_sph`), whereas at ramified places where spherical Satake parameters do not exist, `Ray v f alpha` and the rational zeta-integral order `HasRationalZetaIntegral v f o` serve as the exact ramified replacement.
- Downstream, `T586` feeds `T619`, `T512`, `T653`, `T017`, and `T251` (`AutomorphicForms.GeneralLinear.Main`), lying in the import closure of `23+` of the `29` `Results.*` theorems (foremost `Results.ramanujan_selberg`, `Results.riemann_hypothesis_automorphic_and_sato_tate`, `Results.riemann_hypothesis_standard_and_pairs`, `Results.galois_to_automorphic`, `Results.automorphic_to_galois`, and `Results.functoriality_all_representations`).

---

## 2. The definitions

- **`InCuspidalClass`, `IsWhittakerRayAt`, `ClassHasWhittakerRay`, and `Ray`** (`AutomorphicForms.GeneralLinear.WhittakerRays.Defs:13`, `AutomorphicForms.GeneralLinear.WhittakerRays.Defs:24`, `AutomorphicForms.GeneralLinear.WhittakerRays.Defs:28`, `AutomorphicForms.GeneralLinear.WhittakerRays.Defs:29`):
  - `InCuspidalClass f phi` means $\varphi$ is a level-stabilized cusp form (`IsCuspForm phi`, `Lev Set.univ M phi`) sharing almost-everywhere Satake parameters with $f$ (`Same f ...`).
  - `IsWhittakerRayAt v c Phi alpha y` requires that for every $t \in k_v^\times$ of valuation $v(t) = -j$ ($j \in \mathbb{N}$), the global Fourier-Whittaker coefficient $\mathrm{co}_{c, 0}(\Phi)$ transforms along the first-entry diagonal matrix $\mathrm{diag}(t, I_{n-1})$ by
    $$\mathrm{co}_{c, 0}(\Phi)\bigl(y \cdot \iota_v(\mathrm{diag}(t, I_{n-1}))\bigr) \cdot q_v^{\frac{j(n-1)}{2}} \;=\; \alpha^j \cdot \mathrm{co}_{c, 0}(\Phi)(y).$$
  - `ClassHasWhittakerRay v c f alpha` (`Ray v f alpha` when $c = 1$) asserts $\alpha \ne 0$ and existence of $\varphi$ in the cuspidal class of $f$ satisfying `IsWhittakerRayAt v c phi alpha y` for all $y$ with $y_v = 1$ and $\mathrm{co}_{c, 0}(\varphi)(y_0) \ne 0$ at some $y_0$ with $(y_0)_v = 1$.
  *Comparison with classical notion:* Concrete global-Whittaker-coefficient realization of Jacquet-Piatetski-Shapiro-Shalika local Whittaker asymptotic exponents along $\mathrm{diag}(\varpi_v^j, I_{n-1})$, avoiding abstract smooth representation theory of $\mathrm{GL}_n(k_v)$ by isolating $U_1(\varpi_v)$-eigenvectors inside `InCuspidalClass f`.

- **`TruncatedTraceCharacter_2` and `HasRationalZetaIntegral`** (`AutomorphicForms.GeneralLinear.WhittakerRays.Defs:47`, `AutomorphicForms.GeneralLinear.WhittakerRays.Defs:48`):
  `TruncatedTraceCharacter_2 v n R` is the ball-cutoff additive character $x \mapsto \mathbf{1}_{\|x\| \le R} \, \psi_v(\mathrm{tr}\,x)$ on $M_n(k_v)$. `HasRationalZetaIntegral v f o` assigns to $f$ an integer multiplicity function $o : \mathbb{C} \to \mathbb{Z}$ witnessed by non-zero polynomials $P, Q \in \mathbb{C}[X]$ such that $o(z) = \mathrm{mult}_{z^{-1}}(Q) - \mathrm{mult}_{z^{-1}}(P)$ for all $z \ne 0$ and, for every $\varphi$ in the cuspidal class of $f$ and all sufficiently large ball radii $R \gg 1$,
  $$Q(q_v^{-s}) \cdot Z\bigl(\mu, \iota_v, \mathbf{1}_{\|\cdot\| \le R}\,\psi_v \circ \mathrm{tr}, \varphi, s, g\bigr) \;=\; P(q_v^{-s}) \cdot \varphi(g) \qquad (\mathrm{Re}(s) > \sigma).$$
  **Flag on `HasRationalZetaIntegral`:** In classical Godement-Jacquet theory, $L(s, \pi_v)^{-1}$ is defined as the greatest common divisor of all local zeta integrals as $\Psi$ varies over $\mathcal{S}(M_n(k_v))$. Here Lean tests against a *single* explicit family of ball-truncated trace characters $\mathbf{1}_{\|x\| \le R} \psi_v(\mathrm{tr}\,x)$ as $R \to \infty$, which stabilizes to a rational multiple $P(q_v^{-s})/Q(q_v^{-s})$ of $\varphi(g)$ itself (producing negative orders $o(z) < 0$ from forced numerator zeros $P(z^{-1}) = 0$ when ramification drops the local $L$-factor degree below $n$).

- **`Lead`, `Nzr`, and `Rb`** (`AutomorphicForms.GeneralLinear.WhittakerRays.Defs:44`, `AutomorphicForms.GeneralLinear.WhittakerRays.Defs:40`, `AutomorphicForms.GeneralLinear.WhittakerRays.Defs:39`):
  `Rb k E` bounds $\mathrm{ht}_u(\alpha) = \log \|\alpha\| / \log q_u \le E$ for all Whittaker rays of almost-everywhere tempered cusp forms; `Nzr v a m alpha` states that partial Rankin-Selberg Euler products against rank-$m$ tempered forms vanish whenever $\alpha \beta q_v^{-s} = 1$; and `Lead v n a alpha` packages a non-zero moderate-growth function $\Phi$ with Satake system $a$ whose local zeta integral at $v$ satisfies $(1 - \alpha q_v^{-s}) Z(\mu, \iota_v, \Psi, \Phi, s, g) = \Phi(g)$.

---

## 3. The main theorems

1. **Universal Strict $< 1/2$ Whittaker Ray Bound (`St_half`) and Transfer from Almost-Everywhere Bounds (`TotallyRealWhittakerExponentBound`)** (`AutomorphicForms.GeneralLinear.WhittakerRays.Statement:32`, `AutomorphicForms.GeneralLinear.WhittakerRays.Statement:56`):
   - (`St_half`) At *every* finite place $v$ of a number field $k$ satisfying `[TrivialFieldCondition k]`, every local Whittaker ray $\alpha$ of a cusp form $f$ satisfies the Jacquet-Shalika bound $\mathrm{ht}_v(\alpha) < 1/2$ (i.e., $|\alpha| < q_v^{1/2}$).
   - (`TotallyRealWhittakerExponentBound`) Over a totally real field $k \ne \mathbb{Q}$ (`1 < [k : Q]`) assuming exact Rankin-Selberg products off level sets, if a cusp form $f$ has unramified Satake exponents bounded by $\delta$ at almost all places (`Bdd f delta`), then *every* Whittaker ray $\alpha$ at *every* (possibly ramified) finite place $v$ satisfies $\mathrm{ht}_v(\alpha) \le \delta$.

2. **Rational Zeta-Integral Pole-Ray Dictionary and Iwahori Difference Formula (`St_o0`, `St_o1`, `St_o3`, `St_o4`)** (`AutomorphicForms.GeneralLinear.WhittakerRays.Statement:45`, `AutomorphicForms.GeneralLinear.WhittakerRays.Statement:46`, `AutomorphicForms.GeneralLinear.WhittakerRays.Statement:49`, `AutomorphicForms.GeneralLinear.WhittakerRays.Statement:50`):
   Every eigenform $f$ admits a rational order function $o$ (`St_o0`) such that for $z \ne 0$:
   - (`St_o1`) $o(z) > 0 \iff \mathtt{Ray}(v, f, z)$, while $o(z) < 0 \implies \mathrm{ht}_v(z) > 1/2$;
   - (`St_o3`) When $f$ has full-length Iwahori exponents $\alpha$ (`HasIwahoriExponents v f alpha`), $o(z) = \mathrm{count}_z(\alpha) - \mathrm{count}_{z/q_v}(\alpha)$;
   - (`St_o4`) For arbitrary ramification, there exist a list $\alpha$ of length $\le f.n$ ($0 \notin \alpha$, equal to the Iwahori exponents when $|\alpha| = f.n$) and a zero-free numerator multiset $p$ such that $o(z) = \mathrm{count}_z(\alpha) - \mathrm{count}_{z/q_v}(\alpha) - \mathrm{count}_z(p)$.

3. **Isobaric Ray Extraction (`St_endR`) and Multiplicativity of Iwahori Exponents under Weak Products (`St_mul` and `IwahoriExponentsMultiply`)** (`AutomorphicForms.GeneralLinear.WhittakerRays.Statement:42`, `AutomorphicForms.GeneralLinear.WhittakerRays.Statement:53`, `AutomorphicForms.GeneralLinear.WhittakerRays.Statement:58`; proved in `AutomorphicForms.GeneralLinear.Proofs.WhittakerExponentBound.Denominators.Rays:23` and `AutomorphicForms.GeneralLinear.Proofs.WhittakerRays.IwahoriExponentProducts:9`):
   - (`St_endR`) If a real isobaric sum $Y = \boxplus_i (Y.f_i)[Y.x_i]$ has Satake system $a$ satisfying `Lead v Y.rank a alpha` ($\alpha \ne 0$), then some constituent $Y.f_i$ has a Whittaker ray at $\alpha q_v^{Y.x_i}$.
   - (`St_mul` and `IwahoriExponentsMultiply`) Across any weak Rankin-Selberg product $c \times d \approx W$ where $d$ has full Iwahori exponents $\beta$, $\sum_i o'_i(z q_v^{W.x_i}) = \sum_{b \in \beta} o(z / b)$; if $c$ also has full Iwahori exponents $\alpha$, then every constituent $W.f_i$ has full Iwahori exponents $\gamma_i$ and $\bigsqcup_i q_v^{-W.x_i} \gamma_i = \alpha \otimes \beta$.

---

## 4. The proofs, worked through

### Proof 1: Multiplicativity of Iwahori Exponents via Minimum-Norm $q_v$-Shift Cancellation (`IwahoriExponentProducts`)

*Conceptual idea.* When $c$ and $d$ have full Iwahori exponent lists $\alpha$ ($|\alpha| = c.n$) and $\beta$ ($|\beta| = d.n$), each isobaric constituent $W.f_i$ of their weak product $W$ a priori only satisfies the *ramified* decomposition `St_o4`: its exponent list $\gamma_i$ could have length $|\gamma_i| < (W.f_i).n$ with compensating numerator zeros $p_i$! `MultisetCounts.core` and `IwahoriExponentProducts.main` rule out all ramified defect zeros $P = \sum_i q_v^{-W.x_i} p_i = 0$ and force $B = \sum_i q_v^{-W.x_i} \gamma_i = \alpha \otimes \beta$ simultaneously by a finite-multiset cardinality identity followed by a minimum-modulus descent along $z \mapsto z / q_v$.

*Step-by-step derivation (`AutomorphicForms.GeneralLinear.Proofs.WhittakerRays.MultisetCounts:25-89` and `AutomorphicForms.GeneralLinear.Proofs.WhittakerRays.IwahoriExponentProducts:9-58`):*
1. **Summing shifted difference equations (`MultisetCounts.rhs`, `lines 25-36`):** By induction on the list $\beta$ ($0 \notin \beta$), using $\mathrm{count}_z(b \cdot A) = \mathrm{count}_{z/b}(A)$ (`count_mul`), substituting $o(w) = \mathrm{count}_w(\alpha) - \mathrm{count}_{w/q_v}(\alpha)$ (`St_o3`) into $\sum_{b \in \beta} o(z/b)$ yields $\mathrm{count}_z(\alpha \otimes \beta) - \mathrm{count}_{z/q_v}(\alpha \otimes \beta)$.
2. **Cardinality cancellation of the defect multiset $P$ (`MultisetCounts.core`, `lines 38-55`):** Set $Q = q_v$ ($\|Q\| = q_v > 1$ by `ResidueCardinality.one_lt_q`, `AutomorphicForms.GeneralLinear.Proofs.WhittakerRays.ResidueCardinality:11`), $A = \alpha \otimes \beta$, $B = \sum_i q_v^{-W.x_i} \gamma_i$, and $P = \sum_i q_v^{-W.x_i} p_i$. By `St_mul` and `St_o4`, $\mathrm{count}_z(B) - \mathrm{count}_{z/Q}(B) - \mathrm{count}_z(P) = \mathrm{count}_z(A) - \mathrm{count}_{z/Q}(A)$ for all $z \in \mathbb{C}$ (since $0 \notin A, B, P$). Clearing negative terms gives the exact multiset equality
   $$B + Q \cdot A \;=\; A + Q \cdot B + P.$$
   Taking cardinalities (`congrArg Multiset.card`) gives $|B| + |A| = |A| + |B| + |P|$, forcing $|P| = 0$ and hence $P = 0$!
3. **Minimum-modulus $Q$-descent (`MultisetCounts.core`, `lines 56-89`):** With $P = 0$, suppose $B \ne A$. Then the finite non-empty discrepancy set $T = \{z \in A + B \mid \mathrm{count}_z(B) \ne \mathrm{count}_z(A)\}$ attains a minimum norm $\|z_0\| > 0$ (`Finset.exists_min_image`). Since $\mathrm{count}_{z_0}(B) - \mathrm{count}_{z_0/Q}(B) = \mathrm{count}_{z_0}(A) - \mathrm{count}_{z_0/Q}(A)$, inequality at $z_0$ forces $\mathrm{count}_{z_0/Q}(B) \ne \mathrm{count}_{z_0/Q}(A)$, so $z_0 / Q \in T$ with $\|z_0 / Q\| = \|z_0\| / q_v < \|z_0\|$, contradicting minimality of $\|z_0\|$!
4. **Full Iwahori rank on every constituent (`IwahoriExponentProducts.main`, `lines 46-57`):** Since $B = \alpha \otimes \beta$, $\sum_i |\gamma_i| = |B| = |\alpha| \cdot |\beta| = c.n \cdot d.n = \sum_i (W.f_i).n$. Since $|\gamma_i| \le (W.f_i).n$ for every $i$ (`St_o4`), `Finset.sum_eq_sum_iff_of_le` forces $|\gamma_i| = (W.f_i).n$, so `hgammaE` upgrades every $\gamma_i$ to `HasIwahoriExponents v (W.f i) (gamma i)`.

---

### Proof 2: Extracting Local Whittaker Rays from Leading Zeta Poles (`WhittakerDenominatorRays`)

*Step-by-step derivation (`AutomorphicForms.GeneralLinear.Proofs.WhittakerExponentBound.Denominators.Rays:23-92`):*
1. Given `Lead v Y.rank a alpha` ($\alpha \ne 0$), set $s_0 = \frac{\log \alpha}{\log q_v} \in \mathbb{C}$ so $\alpha q_v^{-s_0} = 1$ (`h1`, `lines 32-41`).
2. From $(1 - \alpha q_v^{-s}) Z(\mu, \iota_v, \Psi, \Phi, s, g) = \Phi(g) \ne 0$, `St_eFm` (`heFm`, `line 42`) generates a `ModerateFormSpace` $\mathcal{A}$ with a simple pole relation ($m = 1$) at $s_0$, and `GodementJacquetDenominatorExists` (`heGJ`, `line 43`) provides cleared entire local factors $L(f, s)$ whose zeros at $s$ force `Ray v f (q_v^s)`.
3. Feeding $\mathcal{A}$ into `GodementJacquet.St_end` (`hend`, `line 45`, from `T505`) yields a shifted cuspidal decomposition $x = \{(y_p, f_p, b_p)\}$ whose entire product $\prod_{p \in x} L(f_p, s - y_p)$ has analytic order $\ge 1$ at $s_0$ (`hx3`), hence vanishes at some $(y_p, f_p, b_p) \in x$ (`L(f_p, s_0 - y_p) = 0`, `lines 48-57`), giving `Ray v f_p (q_v^{s_0 - y_p})`.
4. Comparing $x$ against the given isobaric decomposition $x' = \{(-Y.x_i, Y.f_i, b_i)\}$ via Jacquet-Shalika isobaric uniqueness `GodementJacquet.St_same` (`hsame`, `lines 69-85`) matches $(y_p, f_p)$ with $(-Y.x_i, Y.f_i)$ (`Same (Y.f i) f_p` and $y_p = -Y.x_i$). Since $q_v^{s_0 - (-Y.x_i)} = \alpha q_v^{Y.x_i}$ and `Ray` depends only on the cuspidal equivalence class (`RayDependsOnClassOnly`), `Ray v (Y.f i) (alpha * q_v^{Y.x_i})` holds.

---

## 5. What we learn

1. **Ball-truncated trace characters turn local Godement-Jacquet $L$-factors into rational eigenvalues on the form itself:** Evaluating `LocalGodementJacquetZeta` against $\mathbf{1}_{\|x\| \le R} \psi_v(\mathrm{tr}\,x)$ for $R \gg 1$ (`HasRationalZetaIntegral`, `Defs:48`) collapses the matrix integral to a rational function $P(q_v^{-s}) / Q(q_v^{-s})$ *multiplying $\varphi(g)$ directly*, encoding both local Whittaker rays (as poles $o(z) > 0$) and ramification conductor drops (as forced zeros $o(z) < 0$ in $|z| > q_v^{1/2}$).
2. **Pure multiset algebra (`B + Q A = A + Q B + P`) proves Iwahori stability under Rankin-Selberg products:** `MultisetCounts.core` (`Proofs.WhittakerRays.MultisetCounts:38`) proves that whenever two Iwahori-unramified forms have a weak Rankin-Selberg product $W$, *no* constituent of $W$ can acquire deeper wild/ramified conductor drop ($P = 0$ and $|\gamma_i| = n_i$), deduced purely from multiset cardinality conservation and minimum-norm $q_v$-shift descent without computing local $\varepsilon$-factors or Bushnell-Kutzko types.

---

## 6. Human sources

- H. Jacquet, I. I. Piatetski-Shapiro, and J. Shalika, *Conducteur des représentations du groupe linéaire*, Mathematische Annalen 256 (1981), no. 2, pp. 199-214.
- H. Jacquet, I. I. Piatetski-Shapiro, and J. Shalika, *Rankin-Selberg convolutions*, American Journal of Mathematics 105 (1983), no. 2, pp. 367-464.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic representations. I*, American Journal of Mathematics 103 (1981), no. 3, pp. 499-558.
- R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics, vol. 260, Springer-Verlag, Berlin-New York, 1972.

*Notes on attribution and novelty:*
- `St_half` (`WhittakerRays.Statement`, line 32) formalizes the Jacquet-Shalika $< 1/2$ exponent bound extended to all finite places via local Whittaker asymptotics (Jacquet and Shalika 1981, Section 2.5; Jacquet, Piatetski-Shapiro, and Shalika 1983, Section 8).
- For the ball-truncated trace-character rational order formalism `HasRationalZetaIntegral` (`WhittakerRays.Defs`, line 48) and the multiset-cardinality / minimum-modulus $q_v$-shift proof of `IwahoriExponentsMultiply` (`MultisetCounts.core`, line 38; `IwahoriExponentProducts.main`, line 9) bypassing local Langlands classification at Iwahori level, no prior human publication with this exact argument was found (`none found`; searched: `"truncated trace character" rational Godement-Jacquet zeta integral order Iwahori exponents`, `"B + Q A = A + Q B + P" multiset Iwahori exponents Rankin-Selberg product`).

---
