# T619: `AutomorphicForms.GeneralLinear.BoundedCoefficients`

*Written by `Gemini 4 Carbon at high effort` (`w01`, Phase 2 proof walkthrough).*

## 1. What the topic builds and why

`AutomorphicForms.GeneralLinear.BoundedCoefficients` (`2` files, `58` lines, `14` declarations) formulates the quantitative single-finite-place matrix-coefficient, $L^p$-integrability, and Iwahori $U_{v,i}$-eigenvalue bootstrap (`OneFinitePlace` and `EigenvalueToEigenform`), proved in `T017` (`AutomorphicForms.GeneralLinear.Proofs.BoundedCoefficients.*`). Given an almost-everywhere unramified Satake exponent bound $\delta \in [0, 1/2)$ (`Bdd f delta`) together with weak Rankin-Selberg products `WPr k` and single-place ray transfer `T1F k` (from `T586`), `T619` upgrades $\delta$ at *every* finite place $v$ into:
1. A uniform Harish-Chandra spherical-majorant matrix-coefficient bound $\|c(h)\| \le C \, \Xi(h) \, \mathrm{nd}(h)^\sigma$ for every $\sigma > \delta$ (`St_coef`);
2. Local $L^p$-integrability on $\mathrm{SL}_{m+1}(k_v)$ at the critical threshold $p = \frac{2}{1 - 2\delta}$ (`St_end`);
3. The exact Iwahori $U_{v,i}$-operator eigenvalue bound $\|c\| \le q_v^{\frac{i(m+1-i)}{2}} q_v^{\min(i, m+1-i)\delta}$ for all $1 \le i \le m$ (`St_end`, `St_bd`, `St_Bd`).

Within `out/MAP.md` (`MAP_5.md`, `AutomorphicForms` group), `T619` sits directly between `T586` (`WhittakerRays`) / `T512` (`TemperedEverywhere`) and the final finite-place Ramanujan-Selberg corollaries (`T653` `FiniteTemperedness`, `T521` `TemperedCorollaries`, `T251` `AutomorphicForms.GeneralLinear.Main`), feeding `23+` of the `29` `Results.*` theorems (foremost `Results.ramanujan_selberg`, `Results.riemann_hypothesis_automorphic_and_sato_tate`, `Results.riemann_hypothesis_standard_and_pairs`, and `Results.functoriality_all_representations`).

---

## 2. The definitions

- **`nd` and `MajorantWithLpBound`** (`AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace:13`, `AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace:14`):
  - For $g \in \mathrm{GL}_{m+1}(K)$ over a normed field $K$, `nd g` is the projective scale-invariant matrix norm
    $$\mathrm{nd}(g) \;=\; \frac{\bigl(\sum_{a, b} \|g_{a, b}\|\bigr)^{m+1}}{\|\det g\|}.$$
    (Note that $\mathrm{nd}(z g) = \mathrm{nd}(g)$ for $z \in K^\times$, and on $\mathrm{diag}(\varpi^{-l_1}, \dots, \varpi^{-l_{m+1}})$ with $l_1 \ge \dots \ge l_{m+1}$, $\mathrm{nd}(g) \asymp q_v^{(m+1) l_1 - \sum_j l_j}$.)
  - `MajorantWithLpBound d Xi` requires $\Xi : \mathrm{GL}_{m+1}(K) \to \mathbb{R}$ to satisfy `HarishChandraFunctionProperties d Xi`, dominate compact-set integrals $\int_\Omega \|W_y(z g)\|\, d\nu(z) \le C \, \Xi(g) \, \mathrm{nd}(g)^{d\sigma}$ for every uniform torus-bounded Whittaker family $W$ (`UniformTorusBound d sigma W`, $\sigma \ge 0$), and satisfy $h \mapsto \Xi(h) \, \mathrm{nd}(h)^{d\sigma} \in L^p(\mathrm{SL}_{m+1}(K))$ whenever $0 \le \sigma < 1/2$ and $p(1 - 2\sigma) > 2$.
  *Comparison with classical notion:* Concrete $p$-adic Harish-Chandra $\Xi$-majorant coupled with explicit projective matrix-norm power $\mathrm{nd}(g)^\sigma$, matching cowell-known Cowling-Haagerup-Howe / Silberger matrix-coefficient $L^p$-integrability thresholds without invoking Plancherel measure or $K$-type asymptotic expansions.

- **`GdD` and `PtD`** (`AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace:22`, `AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace:23`):
  `GdD delta v w` asserts that for every $\sigma > \delta$, a local function $w : \mathrm{GL}_{m+1}(k_v) \to \mathbb{C}$ satisfies $\|w(\mathrm{up}(\mathrm{diag}(t)\kappa))\| \le C_\sigma \, \mathrm{bd}(1, \sigma, t)$ along the mirabolic $\mathrm{GL}_m(k_v)$ torus; `PtD delta v phi h` asserts `UniformTorusBound 1 sigma` on the full $\mathrm{GL}_{m+1}(k_v)$ local Whittaker function `AdaptedFunctions.lw v 1 psi y` for every $\psi$ in the cuspidal class of $\varphi$, every $y$ with $y_v = 1$, and every $\sigma > \delta$.

- **`UEigenvalueOnEigenform`** (`AutomorphicForms.GeneralLinear.BoundedCoefficients.EigenvalueToEigenform:10`):
  States that if a cusp form $f$ is an eigenfunction of the $i$-th Iwahori operator $U_{v, i}$ with eigenvalue $c$ (`IsUOperatorEigenfunction v i f.phi c`), then there exists a *global Satake eigenform* $g$ (`Eigen g`) of the same rank $g.n = f.n$ that is also a $U_{v, i}$-eigenfunction with the same eigenvalue $c$.
  **Flag:** Because $f$ in `IsUOperatorEigenfunction` is not assumed a priori to be a Hecke eigenform away from $v$, `UEigenvalueOnEigenform` diagonalizes the commuting unramified Hecke operators outside the level inside the finite-dimensional $U_{v,i} = c$ eigenspace (`OrthogonalCuspidalFamilyCardBound` from `T505`) before applying almost-everywhere Satake bounds!

---

## 3. The main theorems

1. **Torus-Bound-to-Matrix-Coefficient Majorant (`St_coef`)** (`AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace:39`; proved in `AutomorphicForms.GeneralLinear.Proofs.BoundedCoefficients.MatrixCoefficientBound:11`):
   If $\delta \ge 0$, `PtD delta v phi_0 hphi` holds, $\psi$ lies in the cuspidal class of $\varphi_0$, $\Xi$ satisfies `MajorantWithLpBound 1 Xi`, and $c : \mathrm{GL}_{m+1}(k_v) \to \mathbb{C}$ is smooth on the left and killed by every finitely supported measure $\mu$ annihilating $\psi$ locally (`aJ v mu psi = 0`), then for every $\sigma > \delta$ there exists $C \in \mathbb{R}$ such that $\|c(h)\| \le C \, \Xi(h) \, \mathrm{nd}(h)^\sigma$ for all $h \in \mathrm{GL}_{m+1}(k_v)$.

2. **Local $L^p$-Integrability and Iwahori $U_{v,i}$-Eigenvalue Bound (`St_end` and `St_bd`)** (`AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace:41`, `AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace:42`; `St_bd` proved in `AutomorphicForms.GeneralLinear.Proofs.BoundedCoefficients.Main:11`):
   Under `WPr k` and `WhittakerExponentBound.T1F k`, `FinitePlaceBoundOfAlmostEverywhere k` holds: any almost-everywhere exponent bound $\delta$ (`Bdd f delta`, automatically forcing $\delta \ge 0$) implies at *every* finite place $v$:
   - when $\delta < 1/2$, local $L^p$-integrability `LpAt (2 / (1 - 2 * delta)) (finitePlaceEmbedding v) psi` on $\mathrm{SL}_n(k_v)$;
   - for every unramified Satake parameter $z \in a_v$, $\|z\| \le q_v^\delta$;
   - for every $1 \le i < n$ and every $U_{v,i}$-eigenvalue $c$, $\|c\| \le q_v^{\frac{i(n - i)}{2}} q_v^{\min(i, n - i)\delta}$.

3. **Soluble-Tower and Base-Change Propagation (`St_Bd`)** (`AutomorphicForms.GeneralLinear.BoundedCoefficients.OneFinitePlace:43`; proved in `AutomorphicForms.GeneralLinear.Proofs.BoundedCoefficients.Main:51`):
   `LastBd` holds, propagating `FinitePlaceBoundOfAlmostEverywhere` from totally real fields across CM fields and arbitrary soluble / weak-induction extensions $K/\mathbb{Q}$.

---

## 4. The proofs, worked through

### Proof 1: Matrix-Coefficient Bound from Torus-Bounded Whittaker Functions (`MatrixCoefficientBound.main`)

*Conceptual idea.* Any smooth matrix-coefficient-like functional $c(h) = \ell(R_h \psi)$ factored through the local span of $\psi$ can be expressed via the mirabolic Poincare-Parseval / Kirillov inner-product model (`FiniteTemperedness.Coefficients.Bound.core`) in terms of compact-open averages $\int_\Omega \|W_\psi(z h)\|\, d\nu(z)$ of the local Whittaker function $W_\psi = \mathtt{AdaptedFunctions.lw}(v, 1, \psi, y)$. Once `PtD` supplies the torus bound on $W_\psi$, `MajorantWithLpBound.maj` converts those compact averages directly into $\Xi(h) \, \mathrm{nd}(h)^\sigma$.

*Step-by-step derivation (`AutomorphicForms.GeneralLinear.Proofs.BoundedCoefficients.MatrixCoefficientBound:11-18`):*
1. Verify non-negativity of the target majorant $h \mapsto \Xi(h) \, \mathrm{nd}(h)^\sigma$ from `hXi.p.pos` and $\mathrm{nd}(h) \ge 0$.
2. Invoke `FiniteTemperedness_coef.core` (`line 13`), which reduces $\|c(h)\| \le C \, \Xi(h) \, \mathrm{nd}(h)^\sigma$ to bounding $\int_\Omega \|W_\psi(z h)\|_e\, d\nu(z)$ for any Haar measure $\nu$, compact set $\Omega \subset \mathrm{GL}_{m+1}(k_v)$, and $y$ with $y_v = 1$.
3. Apply `zn` (`line 16`) to verify center-unipotent norm invariance `NormInvariantUnipotentCentre` of $W_\psi$, combine with the torus bound `hP psi y hpsi b sigma sigma_0` (`UniformTorusBound 1 sigma`), and feed both into `hXi.maj` (`d = 1`, `lines 15-17`) to obtain $\int_\Omega \|W_\psi(z h)\|_e\, d\nu \le C \, \Xi(h) \, \mathrm{nd}(h)^\sigma$.

---

### Proof 2: Single-Place Bootstrap and Soluble-Tower Induction (`BoundedCoefficients.Main`)

*Step-by-step derivation (`AutomorphicForms.GeneralLinear.Proofs.BoundedCoefficients.Main:11-84`):*
1. **Reduction to eigenforms and automatic non-negativity $\delta \ge 0$ (`lines 13-37`):** Using `ExactTransfers.St_rep` and `UEigenvalueOnEigenform` (`rU`, `line 21`), `St_bd` reduces to forms satisfying `Bdd f delta`. Writing $n = m + 1$, at any unramified place $u$ where $f$ has Satake multiset $a$ with $\forall z \in a,\; \|z\| \le q_u^\delta$, unitary central character normalization `(chr k).1` forces $\prod_{z \in a} \|z\| = 1$ (`h3`, `line 31`). If $\delta < 0$, then $\prod_{z \in a} \|z\| \le (q_u^\delta)^{m+1} < 1$ since $q_u > 1$ (`q1 u`), a contradiction! Thus $\delta \ge 0$ (`h0`).
2. **Mirabolic recursion to full torus bound (`lines 38-49`):** `St_good` (`gd`) uses the $(m+1) \times m$ local functional equation (`LocalFunctionalEquation_2` + recurrent non-vanishing power-series inequality `St_42` on radius $r = q_v^{1/2 - \delta}$) together with `FlatTypesOfWeakProducts` (`typ`) to prove `GdD delta v (act mu w)`, which `St_ptF` upgrades to `PtD delta v phi hphi` (`pt`, `line 38`). Then:
   - (`L^p` branch, `lines 40-43`) `EigenformClassNonempty` picks a class representative $\psi$, and `St_end` (`en`) yields `LpAt (2 / (1 - 2 * delta))`;
   - (Unramified Satake branch, `lines 44-47`) `WhittakerRays.St_sph` turns $z \in a_v$ into `Ray v f z`, so `T1F` gives $\mathrm{ht}_v(z) \le \delta$, i.e., $\|z\| \le q_v^\delta$;
   - (Iwahori $U_{v,i}$ branch, `lines 48-49`) `RecurrencesAndSeparation.St_lvl` transfers the $U_{v,i}$-eigenvalue $c$ to a class representative $\psi$, where `St_end` gives $\|c\| \le q_v^{i(m+1-i)/2} q_v^{\min(i, m+1-i)\delta}$ (proved by testing $U_{v,i}\psi = c\psi$ against `LpAt` matrix-coefficient decay along powers of $\mathrm{diag}(\varpi_v, \dots, \varpi_v, 1, \dots, 1)$).
3. **Soluble-tower ascent (`boundedCoefficients_of_hypotheses`, `lines 51-84`):** `ExponentBoundOfWeakInduction` (`t1`) lifts `T1F` across prime-degree Galois steps $L/k$ (`up`, `lines 54-59`), while `St_t10` seeds `T1F` on all totally real fields (`tr`, `line 60`). Inducting along the soluble tower `hK` via `St_sol` and `CMFieldGaloisOverTotallyReal` (`cKG`, `lines 61-75`) extends `T1F` and `WPr` (via saturated place sets `St_sat`) to all soluble extensions $K$, establishing `St_Bd`.

---

## 5. What we learn

1. **Unitary central character automatically enforces $\delta \ge 0$ (`Main:28-37`) and pins the sharp $L^p$ threshold $p = 2/(1 - 2\delta)$:** As $\delta \downarrow 0$ (achieved once the Langlands-Shahidi / Rankin-Selberg tensor-power trick or Galois purity drives $\delta \to 0$ in `T653`), $p = \frac{2}{1 - 2\delta} \downarrow 2^+$ recovers temperedness (every matrix coefficient in $L^{2+\varepsilon}(\mathrm{SL}_n(k_v))$) and $\|c\| \le q_v^{i(n-i)/2}$ for every Iwahori operator $U_{v,i}$.
2. **Recurrent zero-free disc bounds (`St_42` + `LocalFunctionalEquation_2`) propagate mirabolic Whittaker bounds without local Langlands classification:** Instead of classifying irreducible generic representations of $\mathrm{GL}_{m+1}(k_v)$ via Zelevinsky segments, `OneFinitePlace:26-36` views the $(m+1) \times m$ Rankin-Selberg series in $\varpi_v^j$ as a rational series free of zeros/poles in the disc of radius $r = q_v^{1/2 - \delta}$, bounding its $j$-th Fourier-Whittaker layer by $C (j+1)^D r^{-j}$ directly from Cauchy/recurrence estimates.

---

## 6. Human sources

- W. Luo, Z. Rudnick, and P. Sarnak, *On Selberg's eigenvalue conjecture*, Geometric and Functional Analysis 5 (1995), no. 2, pp. 387-401.
- M. Cowling, U. Haagerup, and R. Howe, *Almost $L^2$ matrix coefficients*, Journal of für die reine und angewandte Mathematik 387 (1988), pp. 97-110.
- H. Jacquet, I. I. Piatetski-Shapiro, and J. Shalika, *Rankin-Selberg convolutions*, American Journal of Mathematics 105 (1983), no. 2, pp. 367-464.

*Notes on attribution and novelty:*
- `MajorantWithLpBound` and `St_end` (`OneFinitePlace`, lines 14 and 41) formalize the quantitative Harish-Chandra $\Xi$-function matrix-coefficient and $L^p$-integrability threshold $p > 2/(1 - 2\delta)$ (Cowling, Haagerup, and Howe 1988, Theorem 1 and Section 2) coupled with the Luo-Rudnick-Sarnak ramified place propagation strategy (Luo, Rudnick, and Sarnak 1995, Section 3) and $(m+1)\times m$ Rankin-Selberg local functional equations (Jacquet, Piatetski-Shapiro, and Shalika 1983, Section 2.7).
- For the elementary rational-recurrence zero-free-disc bootstrap `St_42` (`OneFinitePlace`, line 26) and the explicit projective norm $\mathrm{nd}(g) = (\sum \|g_{a,b}\|)^{m+1} / \|\det g\|$ formulation bypassing Zelevinsky's $\mathrm{GL}_n(k_v)$ classification, no prior human publication with this exact proof was found (`none found`; searched: `"EventuallyRecurrentNoZeroInDisc" Whittaker torus bound GL_n`, `"IsUOperatorEigenfunction" "2 / (1 - 2 * delta)" Iwahori eigenvalue bound without Zelevinsky classification`).

---
