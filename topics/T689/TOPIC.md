# T689: `AutomorphicForms.GeneralLinear.HarishChandraFunction` --- Unified Archimedean and Non-Archimedean Harish-Chandra $\Xi$ Majorants and Almost-$L^2$ Cusp-Form Matrix Coefficients

*Walkthrough written by `Gemini 4 Carbon at high effort`.*

## 1. What the topic builds and why

`T689` (`AutomorphicForms.GeneralLinear.HarishChandraFunction`, `1` file `Statement.lean`, `16` lines, `3` declarations, `0` axioms, `0` `sorry` tokens; proved in `AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.*` across `11` files / `1,069` lines inside `T004` and wired in `AutomorphicForms.GeneralLinear.EveryPlace.Assembly:2715, 2717, 2744`) formulates the **unified local Harish-Chandra spherical majorant $\Xi$ interface** on $\mathrm{GL}_{m+1}(K)$ across both archimedean fields ($K = \mathbb{R}, \mathbb{C}$) and non-archimedean completions ($K = k_v$) together with the **Cowling--Haagerup--Howe matrix-coefficient integrability criterion** turning $\Xi$-bounds into $L^p(\mathrm{SL}_{m+1}(K))$ integrability for all $p > 2$.

In the global Ramanujan--Petersson and Selberg $1/4$ machine of `AutomorphicForms.GeneralLinear`, local temperedness at an arbitrary place (archimedean in `T656 GlobalArchimedeanVectors` / `T647 ArchimedeanBounds`, or ramified non-archimedean in `T653 FiniteTemperedness`) proceeds by bounding local Whittaker torus tails ($\mathrm{UniformTorusBound}(d, \sigma, W)$ with $\sigma \to 0^+$ or polynomial recurrence growth $(j+1)^D q_v^{-j/2}$), integrating over compact neighborhoods to obtain a $\Xi$-majorant bound $\mathrm{XiB}(\Xi)$ on diagonal cuspidal inner-product matrix coefficients $h \mapsto \langle R_{j(h)}\psi, \psi\rangle$, and converting $\mathrm{XiB}(\Xi)$ into $\mathrm{HasAlmostSquareIntegrableCoefficient}(j, \psi)$ (membership in $\bigcap_{p > 2} L^p(\mathrm{SL}_{m+1}(K))$), which `T672 TemperedSphericalParameters` and `T573 TemperedEverywhere` then feed into local Godement--Jacquet matrix-ball integrals to force $\operatorname{Re}(\mu_i) = 0$ and $|\alpha_{v, i}| = 1$. `T689` isolates the three exact local harmonic-analysis theorems making that bridge work uniformly at every place of a number field:

1. **`ExistsArchimedeanHarishChandraXi` (`Statement:10`):** Existence on $\mathrm{GL}_{m+1}(\mathbb{K})$ ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, real dimension $d = \mathrm{dd}(\mathbb{K}) \in \{1, 2\}$) of a non-negative majorant $\Xi : \mathrm{GL}_{m+1}(\mathbb{K}) \to \mathbb{R}$ satisfying $\mathrm{HarishChandraFunctionProperties}(\mathrm{dd}(\mathbb{K}), \Xi)$.
2. **`ExistsNonarchimedeanHarishChandraXi` (`Statement:11`):** Existence on $\mathrm{GL}_{m+1}(k_v)$ (for every number field $k$ and finite place $v \in \mathrm{Pl}(k)$, $d = 1$) of $\Xi : \mathrm{GL}_{m+1}(k_v) \to \mathbb{R}$ satisfying $\mathrm{HarishChandraFunctionProperties}(1, \Xi)$.
3. **`CuspFormCoefficientBoundedByXi` (`Statement:12`):** For any continuous local embedding $j : \mathrm{GL}_{m+1}(K) \to^* \mathrm{GL}_{m+1}(\mathbb{A}_k)$, any $\Xi$ satisfying $\mathrm{HarishChandraFunctionProperties}(d, \Xi)$, and any global cusp form $\psi$ ($\mathrm{IsCuspForm}(\psi)$), if the diagonal $L^2$-correlation $h \mapsto \mathrm{ip}(R_{j(h)}\psi, \psi)$ satisfies $\mathrm{XiB}(\Xi)$, then $\mathrm{HasAlmostSquareIntegrableCoefficient}(j, \psi)$ holds.

On the global route map (`out/MAP.md` Trunk C and `out/map/MAP_5.md`), `T689` is imported directly by `T573 TemperedEverywhere` and `T004 Proofs`, lying in the syntactic import closure of **`16+` `Results.*` theorems** (and via `T004`/`T360` feeding **`23` of the `29` `Results.*` theorems**, notably `Results.ramanujan_selberg`, `Results.eigenvalue_one_quarter_implies_artin`, and `Results.riemann_hypothesis_automorphic_and_sato_tate`).

---

## 2. The definitions

We read the three propositions of `HarishChandraFunction/Statement.lean` together with every definition they invoke from `TemperedEverywhere/Defs.lean:28`--`43` and `GodementJacquet/HarishChandraFunction.lean:18`--`21`.

- **Matrix size `sz`, torus Whittaker decay weight `bd`, and `UniformTorusBound`** (`AutomorphicForms.GeneralLinear.TemperedEverywhere.Defs:28`--`30`):
  - For $g \in \mathrm{GL}_n(K)$ over a normed field $K$, the polynomial matrix size is
    $$\mathrm{sz}(g) = 1 + \sum_{a, b \in \mathrm{Fin}\ n} \bigl(\|g_{a, b}\| + \|(g^{-1})_{a, b}\|\bigr) \ge 1.$$
  - For $t : \mathrm{Fin}\ m \to K^\times$, $d \in \mathbb{N}$, and exponent loss $\sigma \in \mathbb{R}$, the half-modulus-shifted torus bound is
    $$\mathrm{bd}(d, \sigma, t) = \prod_{i=0}^{m-1} \|t_i\|^{d (m/2 - i - \sigma)},$$
    and $\mathrm{UniformTorusBound}(d, \sigma, W)$ (`:30`, for $W : Y \to \mathrm{GL}_{m+1}(K) \to \mathbb{C}$) means that on every compact set $\Omega \subseteq \mathrm{GL}_{m+1}(K)$, there exists $C \in \mathbb{R}$ such that $\|W_y(\mathrm{up}(\mathrm{dg}(t)) \cdot o)\| \le C \cdot \mathrm{bd}(d, \sigma, t)$ for all $y \in Y$, $t \in (K^\times)^m$, and $o \in \Omega$.
  - `NormInvariantUnipotentCentre w` (`:31`) means $\|w(u g)\| = \|w(g)\|$ for all upper-triangular unipotents $u$ (`Uni u`) and $\|w(z I_n \cdot g)\| = \|w(g)\|$ for all central scalars $z \in K^\times$.

- **`GeneralLinearForms.AdaptedFunctions.HarishChandraFunctionProperties` and `XiB`** (`AutomorphicForms.GeneralLinear.TemperedEverywhere.Defs:35, 42`):
  - $\mathrm{HarishChandraFunctionProperties}(d, \Xi)$ (`:35`--`41`, for $d \in \mathbb{N}$ and $\Xi : \mathrm{GL}_{m+1}(K) \to \mathbb{R}$) packages four properties:
    1. `pos`: $\Xi(g) \ge 0$ for all $g \in \mathrm{GL}_{m+1}(K)$;
    2. `maj` (**Whittaker-to-$\Xi$ compact-window majorization**): for every Haar measure $\nu$ on $\mathrm{GL}_{m+1}(K)$, every $\sigma \ge 0$, every family $W : Y \to \mathrm{GL}_{m+1}(K) \to \mathbb{C}$ satisfying `NormInvariantUnipotentCentre (W y)` and $\mathrm{UniformTorusBound}(d, \sigma, W)$, and every compact $\Omega \subseteq \mathrm{GL}_{m+1}(K)$, there exists $C \in \mathbb{R}$ such that for all $y \in Y$ and $g \in \mathrm{GL}_{m+1}(K)$,
       $$\int_\Omega \|W_y(z g)\|\,d\nu(z) \le C \cdot \Xi(g)\,\mathrm{sz}(g)^{2 m d \sigma};$$
    3. `lp` (**almost-$L^2$ integrability on $\mathrm{SL}_{m+1}(K)$**): for every $p > 2$, there exists $\varepsilon > 0$ such that $h \mapsto \Xi(h)\,\mathrm{sz}(h)^\varepsilon$ belongs to $L^p(\mathrm{SL}_{m+1}(K), \mu)$ for every Haar measure $\mu$ on $\mathrm{SL}_{m+1}(K) = \ker(\det)$;
    4. `tor` (**sub-half-modulus Weyl-chamber decay**): for every $\theta \in [0, 1)$, there exists $C \in \mathbb{R}$ such that for all $t : \mathrm{Fin}(m+1) \to K^\times$ and all permutations $\pi \in S_{m+1}$,
       $$\Xi(\mathrm{dg}(t)) \le C \cdot \mathrm{dh}(t \circ \pi)^{d \theta}, \qquad \mathrm{dh}(s) := \prod_{i=0}^m \|s_i\|^{(m/2 - i)}.$$
  - $\mathrm{XiB}(\Xi, c)$ (`:42`) asserts that for every $\varepsilon > 0$, there exists $C \in \mathbb{R}$ such that $\|c(h)\| \le C \cdot \Xi(h)\,\mathrm{sz}(h)^\varepsilon$ for all $h \in \mathrm{GL}_n(K)$ (absorbing any logarithmic/polynomial $(1 + \log \mathrm{sz}(h))^D$ factor into $\mathrm{sz}(h)^\varepsilon$!).
  *Comparison:* **Same** spherical function $\Xi(g) = \int_{K_{\max}} D(\kappa g)^d\,d\nu(\kappa)$ as Harish-Chandra (1958, 1966) in the real/complex case and Silberger (1979) / Waldspurger (2003) in the $p$-adic case (constructed concretely as $X(d, D, \nu, g)$ in `Proofs.HarishChandraFunction.TorusBound:15`), axiomatized here by the exact four operational properties (`pos`, `maj`, `lp`, `tor`) needed by the Whittaker-to-matrix-coefficient pipeline! Notice in particular how `tor` avoids logarithmic factors on the boundary $\theta = 1$ by stating the bound for every $\theta \in [0, 1)$, which still gives $\Xi \cdot \mathrm{sz}^\varepsilon \in L^p(\mathrm{SL}_{m+1}(K))$ for all $p > 2$ by choosing $\theta = (p + 2)/(2p) \in (1/2, 1)$ (`Existence:30`)!

- **`ExistsArchimedeanHarishChandraXi`, `ExistsNonarchimedeanHarishChandraXi`, and `CuspFormCoefficientBoundedByXi`** (`AutomorphicForms.GeneralLinear.HarishChandraFunction.Statement:10`--`12`):
  - The three `Prop` definitions stated in Section 1 above. (As in the modular architecture of `AutomorphicForms.GeneralLinear`, `T689` defines the statement contracts while `T004` proves them in `Proofs/HarishChandraFunction/` and `T360` instantiates them in `EveryPlace/Assembly.lean:2715`--`2744`.)

---

## 3. The main theorems

### Theorem 3.1 (Unified local construction of Harish-Chandra's $\Xi$ function at archimedean and non-archimedean places)
- **Lean declarations:**
  - Statements: `GeneralLinearForms.HarishChandraFunction.ExistsArchimedeanHarishChandraXi` and `ExistsNonarchimedeanHarishChandraXi` (`AutomorphicForms.GeneralLinear.HarishChandraFunction.Statement:10, 11`)
  - Core unified proof: `GeneralLinearForms.Proofs₂.HarishChandraFunction_xi.X_tor`, `maj`, `lp`, and `xi` (`AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.TorusBound:87`, `Majorization:100`, `Existence:20, 103`)
  - Place instantiations: `GeneralLinearForms.Proofs₂.HarishChandraFunction_xiR.main` (`RealPlace:57`), `HarishChandraFunction_xiF.main` (`FinitePlace:10`), and `Main.Top.s_HarishChandraFunction_St_xiR` / `St_xiF` (`EveryPlace.Assembly:2744, 2715`)
- **Statement:**
  For every local field $(K, \|\cdot\|)$ equipped with a maximal compact subgroup $K_p(n) \le \mathrm{GL}_n(K)$ satisfying Iwasawa and Cartan decompositions ($\mathrm{LF}(\mu, d, K_p)$: `IsUnitaryGL` with $d = \dim_{\mathbb{R}} \mathbb{K} \in \{1, 2\}$ for $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and $\mathrm{GL}_n(\mathcal{O}_{k_v})$ with $d = 1$ for $K = k_v$), probability Haar measure $\nu$ on $K_p(m+1)$, and continuous Iwasawa half-modulus $D(u\,\mathrm{dg}(t)\,\kappa) = \mathrm{dh}(t)$ (`IsIwasawaHalfModulus`), the $K_p(m+1)$-bi-invariant spherical integral
  $$\Xi(g) := \int_{K_p(m+1)} D(\kappa g)^d\,d\nu(\kappa)$$
  is finite everywhere and satisfies all four clauses (`pos`, `maj`, `lp`, `tor`) of $\mathrm{HarishChandraFunctionProperties}(d, \Xi)$. Consequently `ExistsArchimedeanHarishChandraXi` and `ExistsNonarchimedeanHarishChandraXi` hold unconditionally.

### Theorem 3.2 ($\Xi$-majorized cuspidal inner products are in $L^p(\mathrm{SL}_{m+1}(K))$ for all $p > 2$)
- **Lean declarations:**
  - Statement: `GeneralLinearForms.HarishChandraFunction.CuspFormCoefficientBoundedByXi` (`AutomorphicForms.GeneralLinear.HarishChandraFunction.Statement:12`)
  - Proof: `GeneralLinearForms.Proofs₂.HarishChandraFunction_l2c.prob` and `main` (`AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.SquareIntegrableCoefficients:14, 50`), instantiated as `Main.Top.s_HarishChandraFunction_St_l2c` (`EveryPlace.Assembly:2717`)
- **Statement:**
  For every number field $k$, normed field $K$, continuous homomorphism $j : \mathrm{GL}_{m+1}(K) \to^* \mathrm{GL}_{m+1}(\mathbb{A}_k)$, function $\Xi$ satisfying $\mathrm{HarishChandraFunctionProperties}(d, \Xi)$, and cusp form $\psi$ on $\mathrm{GL}_{m+1}(\mathbb{A}_k)$ ($\mathrm{IsCuspForm}(\psi)$), if $\mathrm{XiB}(\Xi, h \mapsto \mathrm{ip}(R_{j(h)}\psi, \psi))$ holds, then $\mathrm{HasAlmostSquareIntegrableCoefficient}(j, \psi)$ holds: there exists a $\mathrm{GL}_{m+1}(\mathbb{A}_k)$-invariant probability measure $\mu$ on $\mathrm{GL}_{m+1}(\mathbb{A}_k) \mathbin{/} Z(\mathbb{A}_k)\mathrm{GL}_{m+1}(k)$ such that for every Haar measure $\nu$ on $\mathrm{SL}_{m+1}(K)$ and every $p > 2$,
  $$h \longmapsto \int_{\mathrm{GL}_{m+1}(\mathbb{A}_k) / Z(\mathbb{A}_k)\mathrm{GL}_{m+1}(k)} \psi\bigl(y^{-1} j(h)\bigr)\,\overline{\psi(y^{-1})}\,d\mu(y) \quad \text{belongs to } L^p\bigl(\mathrm{SL}_{m+1}(K), \nu\bigr).$$

---

## 4. The proofs, worked through

### 4.1 Unified real, complex, and $p$-adic proof of `HarishChandraFunctionProperties` (`TorusBound`, `Majorization`, `Existence`, `RealPlace`, `FinitePlace`)

*Conceptual idea:* Instead of writing separate Lie-algebra/differential-equation proofs for $\mathbb{R}, \mathbb{C}$ and Bruhat--Tits combinatorics for $k_v$, `Proofs/HarishChandraFunction/` abstracts a single 10-field local-field structure $\mathrm{LF}(\mu, d, K_p)$ (`HaarMeasureComparison:13`) capturing both settings at once! In `RealPlace:14`--`44`, `car` proves the archimedean Cartan $K A K$ singular-value decomposition $g = x\,\mathrm{dg}(t)\,x'$ directly from spectral diagonalization of the positive-definite Hermitian matrix $g g^H$ (`Matrix.posSemidef_self_mul_conjTranspose`); in `FinitePlace:10`--`19`, elementary-divisor Smith form `LocalCartanDecomposition` supplies $K_v A K_v$. From $\mathrm{LF}(\mu, d, K_p)$, the four clauses of $\mathrm{HarishChandraFunctionProperties}(d, \Xi)$ for $\Xi(g) = \int_{K_p} D(\kappa g)^d\,d\nu(\kappa)$ (`TorusBound:15`) are proved as follows:

1. **Sub-half-modulus torus decay via Gindikin--Karpelevich minor interpolation (`TorusBound.lean:42`--`120`):**
   - Let $E(t) := \min_{a, b} \|t_a / t_b\| \in (0, 1]$ (`InterpolationInequality:16`), so after sorting $\|t_{\sigma(0)}\| \le \dots \le \|t_{\sigma(m)}\|$, reversal gives $\mathrm{dh}(t \circ (\sigma \cdot \mathrm{rev}))^{-1} \ge \sqrt{E(t)}$ (`E_sort` and `e4` at `TorusBound:53`) and in fact $\sqrt{E(t)} \le \mathrm{dh}(t \circ \pi)$ for **every** permutation $\pi$ (`sqrt_le_modulusHalf_comp_perm`, `Existence:124`)!
   - On the one hand, `D1` (`TorusBound:42`--`63`) multiplies $D(\kappa\,\mathrm{dg}(t))$ by the bottom-left principal minor product $\mathrm{bt}(\kappa P)$ (`GodementJacquet.HarishChandraFunction:20`), showing via Bruhat-cell minor bounds (`BruhatCellMinorBound.bound`) that
     $$D(\kappa\,\mathrm{dg}(t)) \cdot \mathrm{bt}(\kappa P) \le \left(\prod_{i=0}^m i!\right)\sqrt{E(t)}.$$
   - On the other hand, `D2` (`TorusBound:65`--`85`) gives the coarse polynomial upper bound $D(\kappa\,\mathrm{dg}(t)) \le ((m + 1) / E(t))^{(m+1)^2}$ everywhere on $K_p$.
   - Given $\theta \in [0, 1)$, `X_tor` (`:87`--`120`) sets $N = (m+1)^2$ and picks the interpolation weight $l = (\theta + 2N)/(1 + 2N) \in (0, 1)$ so that $l - 2N(1 - l) = \theta$ (`:94`)! Raising `D1` to power $l d$ and `D2` to power $(1 - l) d$ (`mix`, `:115`) bounds $D(\kappa\,\mathrm{dg}(t))^d$ pointwise by $A \cdot \sqrt{E(t)}^{d\theta} \cdot \mathrm{bt}(\kappa P)^{-l d}$. Because $0 < l < 1$, the Gindikin--Karpelevich integral $\int_{K_p} \mathrm{bt}(\kappa)^{-l d}\,d\nu(\kappa)$ is **finite** (`gk` at `CompactGroupIntegral:123`, proved by inductive last-row integration `LastRowWeight` / `LastRowIntegral`)! Integrating over $\kappa \in K_p$ gives $\Xi(\mathrm{dg}(t)) \le C \cdot \sqrt{E(t)}^{d\theta} \le C \cdot \mathrm{dh}(t \circ \pi)^{d\theta}$!
2. **Compact-window Whittaker majorization (`Majorization.lean:41`--`140`):**
   - For $z \in \Omega$ ($\Omega$ compact, so entries bounded by $r$) and $g \in \mathrm{GL}_{m+1}(K)$, `entryBound_mul₅` bounds all entries of $z g$ and $(z g)^{-1}$ by $a \cdot \mathrm{sz}(g)$ ($a = (m+1)^2 r$).
   - Iwasawa-decomposing $z g = u\,\mathrm{dg}(t)\,\kappa$ (`:117`) gives $\max(\|t_j\|, \|t_j\|^{-1}) \le a\,\mathrm{sz}(g)$. Factoring $\mathrm{dg}(t) = t_m I_{m+1} \cdot \mathrm{up}(\mathrm{dg}(t_0/t_m, \dots, t_{m-1}/t_m))$ (`diagonal_eq_scalar_mul_blockEmbedding_diagonal`, `:41`) and using left-unipotent and center invariance `(hZ y)` together with $\mathrm{UniformTorusBound}(d, \sigma, W)$ and `bd_le` (`:57`--`77`) gives the pointwise bound
     $$\|W_y(z g)\| \le |C|\,a^{2 m d \sigma}\,\mathrm{sz}(g)^{2 m d \sigma}\,D(z g)^d.$$
   - Averaging $z$ over the right-$K_p$-saturated compact set $\Omega \cdot K_p$ via `avg` (`:129`) and applying the Iwasawa integral shift identity $\int_{K_p} D(x \kappa g)^d\,d\nu(\kappa) = D(x)^d\,\Xi(g)$ (`X_shift`, `:88`--`98`) yields $\int_\Omega \|W_y(z g)\|\,d\nu'(z) \le C' \cdot \Xi(g)\,\mathrm{sz}(g)^{2 m d \sigma}$ (`maj`, `:100`)!
3. **Dyadic Cartan shell summation for $L^p(\mathrm{SL}_{m+1}(K))$ (`Existence.lean:20`--`101`):**
   - Given $p > 2$, set $\varepsilon = (p - 2)/(8p) > 0$, $\theta = (p + 2)/(2p) \in (0, 1)$, and $\eta = d(p - 2)/4 - (p - 2)/8 > 0$ (since $d \ge 1$!).
   - Partition $\mathrm{SL}_{m+1}(K)$ into dyadic Cartan shells $S(l)$ ($l : \mathrm{Fin}(m+1) \to \mathbb{Z}$) where $h = x\,\mathrm{dg}(t)\,x'$ with $\|t_i\| \in [2^{l_i}, 2^{l_i + 1})$ (`:56`). Because $\det h = 1$ forces $\prod_i \|t_i\| = 1$ (`sl_prod`, `:13`), $\mathrm{sz}(h) \le c_1 / E(t)$ (`sz_cartan_le_div`, `:49`), so on $S(l)$:
     $$\bigl(\Xi(h)\,\mathrm{sz}(h)^\varepsilon\bigr)^p \le \bigl(C\,c_1^\varepsilon\,E(t)^{d\theta/2 - \varepsilon}\bigr)^p = (C\,c_1^\varepsilon)^p\,E(t)^{\eta + d}$$
     because $p(d\theta / 2 - \varepsilon) = d(p+2)/4 - (p-2)/8 = d + \eta$!
   - Now `vol` (`DoubleCosetVolume:54`, proved by a Ruzsa covering argument `ruzsa` at `:11`) bounds the $\mathrm{SL}_{m+1}(K)$-Haar volume of the double-coset shell $S(l)$ by $\mu(S(l)) \le V \cdot E(a)^{-d}$! That cancels $E(a)^d$ exactly, leaving $E(a)^\eta \le \prod_{j=0}^m (2 \cdot 2^{-|l_j|})^{\eta/(m+1)}$ (`shell`, `:90`), whose sum over $l \in \mathbb{Z}^{m+1}$ factors into $( \sum_{z \in \mathbb{Z}} (2 \cdot 2^{-|z|})^s )^{m+1} < \infty$ (`tsum_pi`, `geo`, `:99`--`101`)!

### 4.2 Proof of `CuspFormCoefficientBoundedByXi` (`SquareIntegrableCoefficients.lean`)

1. `prob` (`SquareIntegrableCoefficients:14`--`48`) normalizes the pushforward of the finite-volume fundamental-slice measure `mu0 k (m+1)` (`SliceMeasureIntegration`) under $g \mapsto g^{-1} Z(\mathbb{A}_k)\mathrm{GL}_{m+1}(k)$ (checking `mu0 univ != 0` via `St_sa2` at `:20`) to build a $\mathrm{GL}_{m+1}(\mathbb{A}_k)$-invariant probability measure $\mu$ on $\mathrm{GL}_{m+1}(\mathbb{A}_k) \mathbin{/} Z(\mathbb{A}_k)\mathrm{GL}_{m+1}(k)$ satisfying $\int F\,d\mu = c \cdot \int F(g^{-1})\,d\mathrm{mu}_0(g)$ ($c = \mathrm{mu}_0(\mathrm{univ})^{-1}$).
2. In `main` (`:50`--`66`), for any $h \in \mathrm{SL}_{m+1}(K)$ and $p > 2$, `hP.lp p hp` gives $\varepsilon > 0$ with $\Xi \cdot \mathrm{sz}^\varepsilon \in L^p(\mathrm{SL}_{m+1}(K), \nu)$, and $\mathrm{XiB}(\Xi)$ gives $\| \mathrm{ip}(R_{j(h)}\psi, \psi) \| \le C \cdot \Xi(h)\,\mathrm{sz}(h)^\varepsilon$. Since the $\mu$-matrix coefficient equals $c \cdot \mathrm{ip}(R_{j(h)}\psi, \psi)$ (`e` at `:58`--`61`) and is continuous (`St_coef`, `:64`), comparison $(h_L\ \nu\ h_\nu).\mathrm{of\_le\_mul}$ (`:62`) concludes membership in $L^p(\mathrm{SL}_{m+1}(K), \nu)$!

---

## 5. What we learn

1. **One 10-field structure $\mathrm{LF}(\mu, d, K_p)$ proving Harish-Chandra's $\Xi$ bounds for $\mathbb{R}$, $\mathbb{C}$, and $k_v$ simultaneously:** Rather than splitting archimedean and non-archimedean representation theory into disjoint worlds, `Proofs/HarishChandraFunction/` derives both $\Xi$-majorization and $L^{2+\varepsilon}(\mathrm{SL}_{m+1})$ dyadic Cartan integrability from a single Gindikin--Karpelevich minor interpolation $D = (D \cdot \mathrm{bt})^l \cdot D^{1-l} \cdot \mathrm{bt}^{-l}$ (`X_tor`) and Ruzsa double-coset volume cancellation $\mu(S(l)) \cdot E(a)^d \le V$ (`DoubleCosetVolume`).
2. **Bypassing the $\theta = 1$ logarithmic polynomial wall via $\theta = (p + 2)/(2p) < 1$:** Classical treatments of Harish-Chandra's $\Xi(a)$ spend substantial effort establishing the sharp boundary estimate $\Xi(\mathrm{dg}(t)) \asymp \mathrm{dh}(t)\,(1 + \|\log t\|)^r$. By asking only for $\Xi(\mathrm{dg}(t)) \le C_\theta\,\mathrm{dh}(t)^{d\theta}$ for all $\theta < 1$, `TorusBound.lean` gets a 30-line Holder/interpolation proof from $\int_{K_p} \mathrm{bt}(\kappa)^{-l d}\,d\kappa < \infty$, while `Existence.lean` still recovers $\Xi \cdot \mathrm{sz}^\varepsilon \in L^p(\mathrm{SL}_{m+1}(K))$ for **every** $p > 2$!

---

## 6. Human sources

- Harish-Chandra, *Spherical functions on a semisimple Lie group. I, II*, American Journal of Mathematics **80** (1958), no. 2, 241--310 and no. 3, 553--613; and *Discrete series for semisimple Lie groups. II. Explicit determination of the characters*, Acta Mathematica **116** (1966), 1--111 (definition, doubling/majorization inequalities, and Cartan-shell $L^{2+\varepsilon}$ integrability of the spherical function $\Xi$).
- Allan J. Silberger, *Introduction to Harmonic Analysis on Reductive $p$-adic Groups*, Mathematical Notes, vol. 23, Princeton University Press, Princeton, NJ, 1979, Chapter 4; and Jean-Loup Waldspurger, *La formule de Plancherel pour les groupes $p$-adiques (d'apres Harish-Chandra)*, Journal of the Institute of Mathematics of Jussieu **2** (2003), no. 2, 235--333 (Section I, the non-archimedean Harish-Chandra function $\Xi$ on reductive $p$-adic groups).
- Michael Cowling, Uffe Haagerup, and Roger Howe, *Almost $L^2$ matrix coefficients*, Journal fuer die reine und angewandte Mathematik **387** (1988), 97--110 (equivalence between Harish-Chandra $\Xi$-bounds on matrix coefficients and $L^{2+\varepsilon}$ integrability modulo center).
- S. G. Gindikin and F. I. Karpelevich, *Plancherel measure for Riemann symmetric spaces of non-positive curvature* (Russian), Doklady Akademii Nauk SSSR **145** (1962), 252--255 (integrability of negative powers $\mathrm{bt}(\kappa)^{-s}$ of Iwasawa principal minors for $0 < s < d$, used in `X_tor`).

---
