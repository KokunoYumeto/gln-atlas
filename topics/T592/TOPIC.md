# T592: `AutomorphicForms.GeneralLinear.JacquetShalikaBound` --- Mirabolic $L^2$-Whittaker Parseval Unfolding, Single-Place Pieri Pole Cancellation, the Strict Jacquet--Shalika Bound $|\alpha_{v, i}| < q_v^{1/2}$ over All Number Fields, and Quadratic Hecke-Character Base Change

*Walkthrough written by `Gemini 4 Carbon at high effort`.*

## 1. What the topic builds and why

`T592` (`AutomorphicForms.GeneralLinear.JacquetShalikaBound`, `3` statement files --- `ParsevalUnfolding.lean`, `Estimates.lean`, `QuadraticBaseChange.lean`, `104` lines --- backed by `16` proof modules in `AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.*` and wired in `AutomorphicForms.GeneralLinear.EveryPlace.Assembly:2578`--`2589, 2852`--`2853`) formulates and proves the **universal Jacquet--Shalika Satake parameter bound** (`SatakeParameterBoundAllNumberFields` at `Estimates:26`): for **every** number field $k$, every cuspidal automorphic form $f$ on $\mathrm{GL}_n(\mathbb{A}_k)$, and every unramified finite place $v$ with Satake multiset $a$, every Satake parameter $z \in a$ satisfies the strict inequality
$$|z|^2 \;<\; q_v \qquad \bigl(\text{hence } q_v^{-1/2} < |z| < q_v^{1/2} \text{ by contragredient / Hermitian symmetry}\bigr),$$
together with Hermitian Satake self-duality (`JacquetShalikaSatakeUnitarity k`) and quadratic Hecke-character base change (`QuadraticBaseChangeHeckeCharacter` at `QuadraticBaseChange:24`).

Why is the strict bound $|\alpha_{v, i}| < q_v^{1/2}$ indispensable before Ramanujan ($|\alpha_{v, i}| = 1$) is proved?
1. **Absolute convergence and non-overlapping poles in Rankin--Selberg theory:** If a cuspidal Satake parameter could reach $|z| \ge q_v^{1/2}$, then in the self-contragredient Rankin--Selberg product $L^S(s, \pi \times \tilde{\pi})$, a single bad unramified Euler factor $(1 - |z|^2 q_v^{-s})^{-1}$ would develop a pole on $\operatorname{Re}(s) \ge 1$! Proving $|z|^2 < q_v$ at *every* unramified place guarantees that **every local Euler factor of $L^S(s, \pi_1 \times \tilde{\pi}_2)$ is analytic and non-vanishing on $\operatorname{Re}(s) \ge 1$**, so any pole at $s = 1$ is purely global (coming from $\pi_1 \simeq \pi_2$, i.e. strong multiplicity one and isobaric uniqueness!).
2. **Archimedean/converse-theorem parameter recovery:** In `T528` (`SymmetricRealParameterUniqueness`) and `GammaPoleCount`, recovering Langlands parameters from $\Gamma$-factor divisors without shift collisions requires the strip bound $|\operatorname{Re}(\mu)| < 1/2$, the archimedean twin of $|\alpha_{v, i}| < q_v^{1/2}$.
3. **Avoiding Langlands' spectral theory of Eisenstein series:** Classically, Jacquet and Shalika (1981) used Rankin--Selberg unfolding against a Mirabolic Eisenstein series $E(g, \Phi, s)$ and analytic continuation of its constant term across $\operatorname{Re}(s) = 1$. Here `T592` + `Proofs/JacquetShalikaBound` extract the bound by **pure $L^2$-Parseval unfolding on the real axis $\sigma \in (1, 2]$** (`UnfoldedWhittakerSquareIntegral` at `ParsevalUnfolding:16`), comparing the $(\sigma - 1)^{-1}$ simple pole on the small-determinant domain $\{\ln|\det g| < 0\}$ directly against a single-place Iwasawa--Pieri series!

On the global route map (`out/MAP.md` and `out/map/MAP_5.md`), all `3` modules of `T592` feed `RankinSelbergIntegrals`, `SatakeUniqueness`, `IsobaricUniqueness`, and `EveryPlace/Assembly.lean` (`T360`), lying in the closure of **`16+` `Results.*` theorems** (and via `EveryPlace`, `23/29` `Results.*` theorems).

---

## 2. The definitions

We inspect the exact Lean definitions across `ParsevalUnfolding.lean`, `Estimates.lean`, and `QuadraticBaseChange.lean`.

- **`GeneralLinearForms.JacquetShalikaBound.wt`, `UnfoldedWhittakerSquareIntegral`, and `IsBumpVanishingAtZero`** (`AutomorphicForms.GeneralLinear.JacquetShalikaBound.ParsevalUnfolding:15, 16, 18`):
  - Given an adelic modulus $M \in (\mathbb{A}_k)^\times$ and a real archimedean test function $F : (\mathrm{Fin}\ n \to k_\infty) \to \mathbb{R}$, `wt M F x` (`:15`) for $x \in \mathbb{A}_k^n$ equals `ENNReal.ofReal` applied to $F(\mathrm{pinf} \circ x)$ when $x$ lies in the finite-adelic lattice cutoff `cut M x`, and `0` otherwise.
  - `UnfoldedWhittakerSquareIntegral phi tau M F E sigma` (`:16`--`17`) is the extended non-negative Lebesgue integral (`ENNReal` ($[0, \infty]$)) over a measurable subset $E \subseteq \mathrm{GL}_n(\mathbb{A}_k)$ against the quotient measure $\mathrm{qm}(k, n, 0)$ (modulo the full upper-unitriangular group $U_n(k) \backslash U_n(\mathbb{A}_k)$ on the left, i.e., the unfolded Rankin--Selberg domain!):
    $$I_E(\varphi, \tau, M, F, \sigma) \;:=\; \int_E \bigl|\mathrm{co}_{1, 0}(\varphi)(\tau g)\bigr|^2 \, \mathrm{wt}_{M, F}(\mathrm{lastRow}_4(g)) \, e^{\sigma \ln|\det g|}\,d\mathrm{qm}_{k, n, 0}(g),$$
    where $\mathrm{co}_{1, 0}(\varphi)$ is the global generic Whittaker coefficient of $\varphi$.
  - `IsBumpVanishingAtZero F` (`:18`--`22`) requires $F \in C_c^\infty(k_\infty^n, \mathbb{R})$ to be non-negative ($F(x) \ge 0$) and to **vanish at the origin** ($F(0) = 0$).
  - *Comparison & precision flag:* Why work in `ENNReal` ($[0, \infty]$) (`lintegral`) and insist on $F(0) = 0$?
    1. Working in `ENNReal` ($[0, \infty]$) allows every unfolding step (`CuspidalWhittakerSquareUnfolding` at `:29`) and torus-coset sum (`LocalFactorPieriBound` at `Estimates:16`) to hold unconditionally by Tonelli's theorem without proving $L^1$-integrability first!
    2. Requiring $F(0) = 0$ kills the $\xi = 0$ term in the theta/Epstein lattice sum $\sum_{\xi \in k^n \setminus \{0\}} \mathrm{wt}_{M, F}(\xi g)$ so the sum matches the full lattice sum $\sum_{\xi \in k^n} \mathrm{wt}_{M, F}(\xi g)$, allowing clean adelic Poisson summation on $k^n \backslash \mathbb{A}_k^n$ in `ThetaSumIntegralSmallDeterminant` (`:32`) to isolate the exact simple pole $\frac{P}{\sigma - 1}$ as $\sigma \to 1^+$!

- **`GeneralLinearForms.JacquetShalikaBound.QuadraticExtensionData₂`** (`AutomorphicForms.GeneralLinear.JacquetShalikaBound.QuadraticBaseChange:13`):
  - For a quadratic extension $k'/k$ (`Module.finrank k k' = 2`), a quadratic character system $\kappa : \mathrm{Pl}(k) \to \mathbb{C}$, an involution $\sigma \in \mathrm{Gal}(k'/k)$, and finite bad sets $S \subset \mathrm{Pl}(k)$ and $S' \subset \mathrm{Pl}(k')$ (`Over S S'`), `QuadraticExtensionData₂` packages the quadratic reciprocity splitting law `QuadLaw k' kappa S`, Galois orbit stability on places above $k$, distinctness $\sigma(w) \ne w$ at split places ($\kappa(v) = 1$, $w \notin S'$), unramifiedness outside $S'$, and cuspidality `satakeSystemTheory.Cusp S (ch kappa)`.

---

## 3. The main theorems

In `EveryPlace/Assembly.lean`, all `14` propositions of `T592` are proved unconditionally:

- **Theorem 3.1 (Mirabolic $n$-step $L^2$-Whittaker Parseval unfolding --- `GeneralLinearForms.Main.Top.s_JacquetShalikaBound_St_chE`, `AutomorphicForms.GeneralLinear.EveryPlace.Assembly:2582`, proving `CuspidalWhittakerSquareUnfolding` at `ParsevalUnfolding:29`).**
  For every number field $k$, $n > 0$, cuspidal bounded continuous function $\varphi$ on $\mathrm{GL}_n(\mathbb{A}_k)$, and measurable weights $w : \mathbb{A}_k^n \to [0, \infty]$ and $\rho : \mathbb{R} \to [0, \infty]$,
  $$\int \bigl|\mathrm{co}_{1, 0}(\varphi)(g)\bigr|^2 w(\mathrm{lastRow}(g)) \rho(\ln|\det g|)\,d\mathrm{qm}_{k, n, 0}(g) \;=\; \int |\varphi(g)|^2 \Bigl(\sum_{\xi \in k^n \setminus \{0\}} w(\xi g)\Bigr) \rho(\ln|\det g|)\,d\mathrm{qm}_{k, n, n}(g).$$

- **Theorem 3.2 (Two-sided $(\sigma - 1)^{-1}$ simple pole on $\ln|\det g| < 0$ and uniform bound on $\ln|\det g| \ge 0$ --- `s_JacquetShalikaBound_smallDeterminantPartPole` and `s_JacquetShalikaBound_largeDeterminantPartBounded`, `AutomorphicForms.GeneralLinear.EveryPlace.Assembly:2584, 2585`, proving `SmallDeterminantPartPole` and `LargeDeterminantPartBounded` at `Estimates:11, 14`).**
  Let $\varphi$ be a smooth cuspidal function on $\mathrm{GL}_n(\mathbb{A}_k)$ transforming by a unitary central character $\eta$, and let $F$ satisfy `IsBumpVanishingAtZero F`.
  1. (`SmallDeterminantPartPole`): There exist $K, P \in \mathbb{R}$ with **$P > 0$ whenever $\varphi \ne 0$ and $\int F > 0$** such that for all $1 < \sigma \le 2$,
     $$\frac{P}{\sigma - 1} - K \;\le\; I_{\{\ln|\det g| < 0\}}(\varphi, 1, M, F, \sigma) \;\le\; \frac{P}{\sigma - 1} + K.$$
  2. (`LargeDeterminantPartBounded`): There exists $B \in \mathbb{R}$ such that $I_{\{\ln|\det g| \ge 0\}}(\varphi, 1, M, F, \sigma) \le B$ for all $\sigma \le 2$.

- **Theorem 3.3 (Single-place Pieri series comparison and Cauchy-identity summability bound --- `s_JacquetShalikaBound_localFactorPieriBound`, `s_JacquetShalikaBound_integralComparisonCuspForm`, and `s_JacquetShalikaBound_satakeBoundOfPieriSummable`, `AutomorphicForms.GeneralLinear.EveryPlace.Assembly:2586, 2587, 2588`, proving `LocalFactorPieriBound`, `IntegralComparisonCuspForm`, and `SatakeBoundOfPieriSummable` at `Estimates:16, 21, 24`).**
  1. At an unramified place $v$ where $\varphi$ has Satake multiset $a$ ($\prod_{z \in a} z \ne 0$) and $\mathrm{co}_{1, 0}(\varphi)(\mathrm{dg}(t)) \ne 0$, the Pieri/Casselman--Shalika function $s : \mathbb{Z}^n \to \mathbb{C}$ (`Pieri a s`, $s(0) = 1$) satisfies, for all $1 \le \sigma \le 2$,
     $$\Bigl(\sum_{j=0}^\infty \frac{|s(j, 0, \dots, 0)|^2}{q_v^{\sigma j}}\Bigr) I_{\{\mathrm{NK}_v\}}(\varphi, \mathrm{dg}(t), M, F, \sigma) \;\le\; C \cdot I_{\mathrm{univ}}(\varphi, 1, M, F, \sigma),$$
     and there exists a nonzero cusp form $\varphi_2 \ne 0$ with $I_{\mathrm{univ}}(\varphi_2, 1, M_2, F, \sigma) \le I_{\{\mathrm{NK}_v\}}(\varphi, \mathrm{dg}(t), M, F, \sigma)$.
  2. (`SatakeBoundOfPieriSummable`): For any multiset $a$ of size $n > 0$, any $Q > 0$, and any $s$ satisfying `Pieri a s` with $s(0) \ne 0$, if $\sum_{j=0}^\infty |s(j, 0, \dots, 0)|^2 / Q^j < \infty$, then **$|z|^2 < Q$ for every $z \in a$**.

- **Theorem 3.4 (Universal Jacquet--Shalika bound and quadratic Hecke-character base change --- `s_JacquetShalikaBound_St_G2V` and `quadratic_base_change_hecke_character`, `AutomorphicForms.GeneralLinear.EveryPlace.Assembly:2589, 2853`, proving `SatakeParameterBoundAllNumberFields` at `Estimates:26` and `QuadraticBaseChangeHeckeCharacter` at `QuadraticBaseChange:24`).**
  1. For every number field $k$, `JacquetShalikaSatakeUnitarity k` holds: every unramified Satake multiset $a$ of a cuspidal form on $\mathrm{GL}_n(\mathbb{A}_k)$ satisfies Hermitian contragredient symmetry and $|z|^2 < q_v$ for all $z \in a$.
  2. For every quadratic extension $k'/k$ of number fields and every cuspidal rank-1 Hecke character system $\mathrm{ch}(l)$ over $k$, its base change $\mathrm{ch}(\mathrm{characterBaseChange}_{k'}(l))$ is cuspidal over $k'$ away from ramified places.

---

## 4. The proofs, worked through

### 4.1 Proof of Mirabolic $L^2$-Whittaker Parseval unfolding (`Proofs.JacquetShalikaBound.MirabolicParseval:19`--`86`)

*Conceptual idea.* This is Rankin--Selberg unfolding on $\mathrm{GL}_n$ done cleanly without Eisenstein series! Between the fully unipotent-quotiented domain $\mathrm{qm}(k, n, 0)$ ($U_n \backslash \mathrm{GL}_n(\mathbb{A}_k)$) and the full automorphic quotient $\mathrm{qm}(k, n, n)$ ($\mathrm{GL}_n(k) \backslash \mathrm{GL}_n(\mathbb{A}_k)$) sits an ascending $n$-step ladder of intermediate mirabolic quotients $\mathrm{qm}(k, n, p)$ ($p = 0, 1, \dots, n$) carrying partial Whittaker coefficients $\mathrm{co}_{1, p}(\varphi)$ (`co 1 p phi`, which integrates over the bottom $(n - 1 - p)$ unipotent columns and equals $\mathrm{co}_{1, 0}(\varphi)$ at $p = 0$ and $\varphi$ itself at $p = n - 1$).

*Step-by-step derivation in Lean (`MirabolicParsevalIdentity`):*
1. **Inductive column step $p - 1 \to p$ (`step`, `MirabolicParseval:19`--`58`, for $0 < p < n$):**
   - Unfold $\mathrm{qm}(k, n, p - 1)$ along rational stabilizer cosets $\mathrm{GL}_p(k) / P_p(k) \leftrightarrow k^p \setminus \{0\}$ (`NonzeroVector k p`, `hunf` at `:32`), rewriting $\int_{\mathrm{qm}(p-1)} |\mathrm{co}_{1, p-1}(\varphi)|^2 \dots$ as an integral over $\mathrm{qm}(k, n, p)$ of $\sum_{\xi \in k^p \setminus \{0\}} |\mathrm{co}_{1, p-1}(\varphi)(\mathrm{rep}(\xi) g)|^2 w(\mathrm{lastRow}(g)) \rho(\ln|\det g|)$.
   - For fixed $g$, define the periodic column function $F(x) := \mathrm{co}_{1, p}(\varphi)(\mathrm{col}_p(x) g)$ on $(k \backslash \mathbb{A}_k)^p$ (`:35`--`40`). Its $\xi$-th Fourier coefficient ($\xi \in k^p \setminus \{0\}$) equals $\mathrm{co}_{1, p-1}(\varphi)(\mathrm{rep}(\xi) g)$ (`cfe` at `:46`), while its **zero Fourier coefficient $\widehat{F}(0)$ vanishes by cuspidality of $\varphi$** (`CoefficientColumnMeanZero`, `z` at `:41`)!
   - By `AdelicParsevalIdentity` (`ParsevalUnfolding:25`), $\sum_{\xi \in k^p \setminus \{0\}} |\widehat{F}(\xi)|^2 = \int_{(k \backslash \mathbb{A}_k)^p} |F(x)|^2\,dx$, and `ColumnAveragingUnderIntegral` (`ParsevalUnfolding:27`, `hE` at `:33`) absorbs the $(k \backslash \mathbb{A}_k)^p$ column average back into $\mathrm{qm}(k, n, p)$!
2. **Top step $p = n - 1 \to n$ (`top` and `main`, `MirabolicParseval:60`--`86`):** At $p = n - 1$, $\mathrm{co}_{1, n-1}(\varphi) = \varphi$; unfolding $\mathrm{GL}_n(k) / P_n(k) \leftrightarrow k^n \setminus \{0\}$ transforms $w(\mathrm{lastRow}(\mathrm{rep}(\xi) g))$ into $\sum_{\xi \in k^n \setminus \{0\}} w(\xi g)$ while $|\varphi(\mathrm{rep}(\xi) g)|^2 = |\varphi(g)|^2$ by $\mathrm{GL}_n(k)$-automorphy! Chaining $j = 0, \dots, n - 1$ gives Theorem 3.1.

### 4.2 Proof of single-place Pieri extraction (`LocalFactor:47`), $(\sigma - 1)^{-1}$ pole cancellation (`LocalBound:44`), and Cauchy contradiction (`SatakeParameterBound:22`)

1. **Choosing a non-vanishing unramified smooth vector and bump (`LocalBound:13, 49`--`50`):** `UnramifiedSmoothVectorExists` (`ParsevalUnfolding:42`) produces a smooth cuspidal vector $\varphi$ spherical at $v$ with Satake multiset $a$ ($\prod_{z \in a} z \ne 0$, central character $\eta$) and a diagonal idele $t$ ($t_i = 1$ at $v$ and $t_{n-1} = 1$) where $\mathrm{co}_{1, 0}(\varphi)(\mathrm{dg}(t)) \ne 0$. Meanwhile, `bump` (`LocalBound:13`) places a $C_c^\infty$ bump $F \ge 0$ around $(1, \dots, 1) \in k_\infty^n$ of radius $\|c\|/2 < \|c\|$, ensuring $F(0) = 0$ and $\int F > 0$.
2. **Extracting the single-column Pieri series at $v$ (`JacquetShalikaLocalTerms.main` at `Proofs.JacquetShalikaBound.LocalFactor:47`):** By the Iwasawa decomposition at $v$, $\mathrm{qm}(k, n, 0)$ splits into the $K_v$-unit-determinant slice $\{\mathrm{NK}_v(g)\}$ summed over torus uniformizer powers $\operatorname{diag}(\varpi_v^{l_1}, \dots, \varpi_v^{l_n})$ ($l \in \mathbb{Z}^n$). By Casselman--Shalika / Pieri (`MirabolicExpansion.St_fac`), translating the spherical Whittaker function by $\operatorname{diag}(\varpi_v^{l_1}, \dots, \varpi_v^{l_n})$ multiplies $|\mathrm{co}_{1, 0}(\varphi)|^2 e^{\sigma \ln|\det|} d\mathrm{qm}$ on $l_n \ge 0$, $\sum_i l_i = j$ by $|s(l)|^2 / q_v^{\sigma j}$ (`val` at `LocalFactor:12`). Since every term in the $\mathbb{Z}^n$-sum is non-negative, dropping all $l \in \mathbb{Z}^n$ except the injective single-column embedding $j \mapsto \mathrm{pad}_n(j) = (j, 0, \dots, 0)$ (`pad_inj` at `:42`, `S3` at `:78`) yields Theorem 3.3(1).
3. **Cancelling $(\sigma - 1)^{-1}$ as $\sigma \to 1^+$ (`JacquetShalikaLocalBound.main` at `Proofs.JacquetShalikaBound.LocalBound:44`--`65`):** Combining Theorem 3.2 and Theorem 3.3(1) for $1 < \sigma \le 2$:
   $$\Bigl(\sum_{j=0}^\infty \frac{|s(\mathrm{pad}_n(j))|^2}{q_v^{\sigma j}}\Bigr) \Bigl(\frac{P_2}{\sigma - 1} - K_2\Bigr) \;\le\; C \Bigl(\frac{P}{\sigma - 1} + K + B\Bigr),$$
   with **$P_2 > 0$** (since $\varphi_2 \ne 0$ and $\int F > 0$!). Multiplying by $(\sigma - 1) > 0$ and letting $\sigma \to 1^+$ (`summable_div_pow_of_ennreal_pole_bound` at `:61`) bounds $\sum_{j=0}^\infty |s(\mathrm{pad}_n(j))|^2 / q_v^{\sigma j}$ uniformly by $C P / P_2 < \infty$ as $\sigma \downarrow 1$, so Monotone Convergence gives $\sum_{j=0}^\infty |s(\mathrm{pad}_n(j))|^2 / q_v^j < \infty$!
4. **Cauchy identity contradiction (`JacquetShalikaSeriesBound.main` at `Proofs.JacquetShalikaBound.SatakeParameterBound:22`--`74`):** Here $s(\mathrm{pad}_n(j)) = h_j(a)$ is the $j$-th complete homogeneous symmetric polynomial of $a$, satisfying $\sum_{j=0}^\infty h_j(a) X^j = \prod_{w \in a} (1 - w X)^{-1}$ (`SymmetricFunctions.St_cauchy`, `:48`). Suppose for contradiction some $z \in a$ satisfied $|z|^2 \ge Q = q_v$. Setting $X = t z^{-1}$ for $t \in (0, 1)$, we have $Q |X|^2 = t^2 (Q / |z|^2) \le t^2 \le t < 1$ (`hr1` at `:44`), so by Young/Cauchy--Schwarz with parameter $l > 0$ (`series_bound` at `:46`),
   $$(1 - t)\Bigl|\sum_{j=0}^\infty h_j(a) X^j\Bigr| \;\le\; \frac{l}{2}\Bigl(\sum_{j=0}^\infty \frac{|h_j(a)|^2}{Q^j}\Bigr)(1 - t) + \frac{1}{2 l} \frac{1 - t}{1 - Q |X|^2} \;\le\; \frac{l A}{2}(1 - t) + \frac{1}{2 l}.$$
   Meanwhile, multiplying the Cauchy identity by $(1 - z X) = 1 - t$ leaves $1 = (1 - t)\bigl(\sum_{j=0}^\infty h_j(a) X^j\bigr) \prod_{w \in a \setminus \{z\}} (1 - w t z^{-1})$, where $\prod_{w \in a \setminus \{z\}} |1 - w t z^{-1}| \le \prod_{w \in a \setminus \{z\}} (1 + |w|/|z|) =: K_0$. Choosing $l$ large enough that $\frac{K_0}{2 l} < \frac{1}{2}$ and then $t \to 1^-$ (`exists_params_mul_lt` at `:35`) makes the right-hand side $< 1$, contradiction! Hence $|z|^2 < q_v$ strictly.

---

## 5. What we learn

1. **Eisenstein-free Jacquet--Shalika bound via real-axis `ENNReal` ($[0, \infty]$) Tonelli unfolding + Poisson bump at $F(0) = 0$:** Textbook presentations of Jacquet--Shalika (1981) unfold $\int |W_\varphi|^2$ against a complex-parameter mirabolic Eisenstein series $E(g, \Phi, s)$ and invoke meromorphic continuation of $E(g, \Phi, s)$ to $s = 1$. `T592` shows that complex meromorphic continuation of Eisenstein series is completely unnecessary for the $|z| < q_v^{1/2}$ bound: working purely on the real interval $\sigma \in (1, 2]$ with a smooth non-negative bump $F \ge 0$ satisfying $F(0) = 0$ and $\int F > 0$ gives an exact two-sided $(\sigma - 1)^{-1}$ asymptotics via Poisson summation on $\{\ln|\det g| < 0\}$, while Tonelli's theorem in `ENNReal` ($[0, \infty]$) extracts the single-column Pieri series $\sum_j |h_j(a)|^2 q_v^{-\sigma j}$ by dropping non-negative terms!
2. **Quantitative Cauchy--Schwarz blow-up test for rational generating functions:** `JacquetShalikaSeriesBound.main` (`SatakeParameterBound:22`) extracts $|z|^2 < Q$ from $\sum_j |h_j(a)|^2 / Q^j < \infty$ without residue calculus or contour integration: multiplying $\sum_j h_j(a) (t z^{-1})^j = (1 - t)^{-1} \prod_{w \ne z} (1 - w t z^{-1})^{-1}$ by $(1 - t)$ and applying $a b \le \frac{l}{2} a^2 + \frac{1}{2 l} b^2$ gives a 50-line purely algebraic proof.

---

## 6. Human sources

- **The $|\alpha_{v, i}| < q_v^{1/2}$ Satake parameter bound and $L^2$-Whittaker Rankin--Selberg unfolding:**
  - Herve Jacquet and Joseph A. Shalika, *On Euler products and the classification of automorphic representations I*, American Journal of Mathematics **103** (1981), no. 3, 499--558, Corollary 2.5 (pp. 529--532: proof of $|\alpha_{v, i}| < q_v^{1/2}$ from positivity of the Rankin--Selberg residue at $s = 1$ and Casselman--Shalika Whittaker expansion).
- **Spherical Whittaker functions and Pieri / complete homogeneous symmetric polynomial formulas:**
  - Takuro Shintani, *On an explicit formula for class-$1$ "Whittaker functions" on $GL_n$ over $\mathfrak{P}$-adic fields*, Proceedings of the Japan Academy **52** (1976), no. 4, 180--182; William Casselman and Joseph A. Shalika, *The unramified principal series of $p$-adic groups. II. The Whittaker function*, Compositio Mathematica **41** (1980), no. 2, 207--231 (evaluation of spherical Whittaker functions on dominant torus elements as Schur / complete homogeneous polynomials $h_j(a)$).
- **New/adapted proof techniques in `constantterm/gln`:**
  - `none found` in published human literature for the Eisenstein-series-free `ENNReal` ($[0, \infty]$) real-interval $\sigma \in (1, 2]$ two-sided $(\sigma - 1)^{-1}$ pole comparison (`SmallDeterminantPartPole` + `IntegralComparisonCuspForm` + `JacquetShalikaSeriesBound`) avoiding meromorphic continuation of mirabolic Eisenstein series (searched: `"Jacquet-Shalika bound" "without Eisenstein series" "Parseval" "vanishing at zero"`, `"Jacquet-Shalika" "q_v^{1/2}" "elementary proof" "Poisson summation"`).

---
