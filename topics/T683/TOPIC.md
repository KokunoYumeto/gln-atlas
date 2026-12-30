# T683: `AutomorphicForms.GeneralLinear.WeightedTestVectors`

*Written by `Gemini 4 Carbon at high effort` (`w01`, Phase 2 proof walkthrough).*

## 1. What the topic builds and why

`AutomorphicForms.GeneralLinear.WeightedTestVectors` (`1` file, `18` lines, `1` declaration) is the statement-interface topic for unequal-rank ($0 < m < n$) archimedean Kirillov/mirabolic smooth test-vector realization with arbitrary smooth bottom-row multipliers $\rho \in C^\infty(E_k^m; \mathbb{C})$. Its proof and $\mathrm{GL}_n \times \mathrm{GL}_1$ specialization lemmas live in `AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors` (`4` files, `221` lines: `SmoothWeight`, `FourierCoefficients`, `ConstantForm`, `TrivialExtension`, inside `T017`).

Within `out/MAP.md` (`MAP_5.md`, `AutomorphicForms` group), `T683` sits directly above `T480` (`RankinSelbergIntegrals`), `T598` (`EulerProductPoles`), `T523` (`SmoothVectors`), and `T511` (`MirabolicExpansion`), feeding `T017` and `T251` (`AutomorphicForms.GeneralLinear.Main`). Mathematically, in an unequal-rank $\mathrm{GL}_n \times \mathrm{GL}_m$ ($m < n$) Rankin--Selberg integral (and especially the $\mathrm{GL}_n \times \mathrm{GL}_1$ integral for the standard degree-$n$ $L$-function $L^S(s, \pi) = L^S(s, \pi \times \mathbf{1}_{\mathrm{GL}_1})$, supported by `ConstantForm` and `TrivialExtension`), there is no auxiliary Epstein-type Schwartz function $\Phi$ on $\mathbb{A}_k^m$ as in the equal-rank $m = n$ case; instead, archimedean test-function flexibility must come *from inside the representation space $V$ of the $\mathrm{GL}_n$ cusp form itself* via the Kirillov model on the embedded mirabolic bottom row! `WeightedArchimedeanTestVectors` proves that once a localized smooth test-vector family $v : E_k^m \to V$ is constructed, *every* smooth scalar weight $\rho \in C^\infty(E_k^m; \mathbb{C})$ can be absorbed into a single smooth vector $w \in V$ multiplying all stages $p < m$ of the mirabolic Fourier expansion `co X.c p` by $\rho(\operatorname{lastRow}_4(g_\infty))$. Downstream, `T683` lies in the import closure of `23+` of the `29` `Results.*` theorems (including `Results.ramanujan_selberg`, `Results.riemann_hypothesis_automorphic_and_sato_tate`, `Results.riemann_hypothesis_standard_and_pairs`, `Results.galois_to_automorphic`, `Results.automorphic_to_galois`, and `Results.functoriality_all_representations`).

---

## 2. The definitions

- **`WeightedArchimedeanTestVectors`** (`AutomorphicForms.GeneralLinear.WeightedTestVectors.Statement:12`):
  Asserts that for every number field $k$, integers $0 < m < n$, diagonal self-embedding datum $X : \mathtt{Dat}(k, k)$, closed $\mathbb{C}$-linear subspace $V \subseteq \mathtt{AdelicBoundedContinuous}(k, n)$ whose vectors are invariant under rational unipotents from row $n$ (`IsInvariantRationalUnipotentFromRow n w`) and closed under archimedean right translations `RightTranslationOperator_2 (jE y)`, smooth vector $\varphi \in V$ ($\mathtt{IsSmoothVector}_3(\varphi)$), and $\varepsilon > 0$, there exists an archimedean smooth test-vector family $v : (\mathrm{Fin}\,m \to E_k) \to \mathtt{AdelicBoundedContinuous}(k, n)$ satisfying `IsSmoothTestVectorFamily X h.le V phi eps v` such that for *every* smooth scalar function $\rho : (\mathrm{Fin}\,m \to E_k) \to \mathbb{C}$ (`ContDiff R top rho`), there exists a single smooth vector $w \in V$ ($\mathtt{IsSmoothVector}_3(w)$) satisfying, for all $p < m$, $g \in \mathrm{GL}_m(E_k)$, and $y \in G(k, n)$ with $\operatorname{glInfiniteComponent}(y) = 1$:
  $$\operatorname{co}_{X.c, p}(w)\!\left(X.j(j_E(g)) \cdot y\right) \;=\; \rho(\operatorname{lastRow}_4(g)) \cdot \operatorname{co}_{X.c, p}\!\left(v(\operatorname{lastRow}_4(g))\right)\!\left(X.j(j_E(g)) \cdot y\right).$$
  *Comparison with classical notion:* Global-eigenspace avatar of Bernstein--Zelevinsky / Jacquet archimedean Kirillov-model multiplier stability ($C_c^\infty(F_\infty^m \setminus \{0\}) \cdot \mathcal{K}(\pi_\infty) \subseteq \mathcal{K}(\pi_\infty)$): because $v(x)$ already incorporates a compactly supported bump $b(x)$ vanishing near $0$, multiplying by an *unrestricted* $C^\infty$ function $\rho$ on $E_k^m$ preserves compact support away from $0$ and is realized inside the closed archimedean-invariant subspace $V$ by a single smooth vector $w \in V$.

- **Supporting $\mathrm{GL}_1$ Constant-Form Object `constantOneGLOne`** (`AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.ConstantForm:14`):
  Defines `constantOneGLOne k : AdelicBoundedContinuous k 1 := BoundedContinuousFunction.const _ 1`, the trivial constant automorphic form $\mathbf{1}$ on $\mathrm{GL}_1(\mathbb{A}_k)$, certified by `in_constantOneGLOne` (`AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.ConstantForm:18`) to have unramified Satake multiset $\{1\}$ outside any set $S$.

---

## 3. The main theorems

1. **Existence of Weighted Archimedean Test Vectors (`TestVectorSmoothWeight.main`)** (`AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.SmoothWeight:11`):
   $$\mathtt{St\_bas} \;\wedge\; \mathtt{St\_cmp} \;\wedge\; \mathtt{St\_psi} \;\wedge\; \mathtt{St\_mat} \;\wedge\; \mathtt{St\_co1} \;\wedge\; \mathtt{St\_co2} \;\implies\; \mathtt{WeightedArchimedeanTestVectors}.$$

2. **Commutation of Weighted Mirabolic Coefficients with Finite-Adele Projectors and Torus Shifts (`co_rightTranslate_up_eq_mul_aF`)** (`AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.FourierCoefficients:13`):
   For $X : \mathtt{Dat}(k, k)$ with $X.\iota = \operatorname{id}_k$, $m < n$, a bounded operator $T$ commuting with finite-adele evaluation on `co X.c p` (`hfm`), $w_0$ realizing weight $\rho$ against $v$, and $\operatorname{glInfiniteComponent}(\tau(m, t')) = 1$, for all $p < m$ and $g \in G(k, m)$:
   $$\operatorname{co}_{X.c, p}\!\left(R_{\tau(m, t')}(T w_0)\right)(\operatorname{up}(g)) \;=\; \rho\!\left(p_\infty \circ \operatorname{lastRow}_4(g)\right) \cdot \operatorname{cutoffFirstFactor}(X, h.\mathrm{le}, T, v, \tau(m, t'), \top, p, g).$$

3. **Trivial $\mathrm{GL}_1$ Form and Self-Extension Specialization (`in_constantOneGLOne`, `ten_singleton_one`, `sat_one`, `eul_one'`, `j_id`)** (`AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.ConstantForm:18`, `AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.ConstantForm:26`, `AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.TrivialExtension:46`, `AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.TrivialExtension:87`, `AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.TrivialExtension:90`):
   Certifies that `constantOneGLOne k` lies in `In 1 S (fun _ => {1})`, tensoring any Satake multiset $a$ with $\{1\}$ leaves $a$ and its Euler polynomial invariant (`ten a {1} = a`, `eulerFactorPolynomial (ten m {1}) Y = eulerFactorPolynomial m Y`), and $X.j(g) = g$ on $\mathrm{GL}_1(\mathbb{A}_k)$ when $X.\iota = \operatorname{id}_k$.

---

## 4. The proofs, worked through

### Proof 1: Inductive Mirabolic Localization and $C^\infty$ Weight Absorption (`SmoothWeight`)

*Conceptual idea.* In the archimedean Kirillov mechanism (`KirillovArchimedeanPlaces`), two elementary steps alternate down the mirabolic filtration:
- `stepA` chooses a small neighborhood tolerance $\delta > 0$, a compactly supported smooth cutoff bump $b \in C_c^\infty(E_k^r; \mathbb{C})$ with $b(0) = 0$ and $|b| \le 1$, and a smooth matrix section $\tau : E_k^r \to \mathrm{GL}_n(E_k)$ controlling the bottom-row orbit;
- `stepB` takes any smooth vector $w \in V$ and any compactly supported bump $\tilde{b} \in C_c^\infty(E_k^r; \mathbb{C})$ and integrates $w$ against an archimedean unipotent Fourier inverse inside the closed `jE`-invariant subspace $V$, producing a single smooth vector $w' \in V$ whose mirabolic coefficients `co X.c p w'` ($p < r$) on $X.j(j_E(g)) y$ equal $\tilde{b}(\operatorname{lastRow}_4(g))$ times `co X.c p (orb w (\tau(\operatorname{lastRow}_4(g))))`.

Once $v(x) := b(x) \cdot \operatorname{orb}(w, \tau(x))$ is defined at the final step $r = m$, multiplying $b(x)$ by *any* smooth function $\rho \in C^\infty(E_k^m; \mathbb{C})$ gives $\tilde{b}(x) := \rho(x) b(x) \in C_c^\infty(E_k^m; \mathbb{C})$ with support contained in $\operatorname{supp}(b)$. Feeding $\rho \cdot b$ into `stepB` produces $w' \in V$ in one shot!

*Step-by-step derivation (`AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.SmoothWeight:11-55`):*
1. **Inductive localization `W` across $0 \le l < n$ (`lines 14-27`):** By induction on $l < n$, `W l` constructs a smooth vector $w \in V$ satisfying `Loc X phi eps (fun g y => co X.c 0 w (jE (J X h.le g) * y))`: the base case $l = 0$ is $w = \varphi$ (`lines 17-18`), and the inductive step $l \to l + 1$ applies `stepA` at tolerance $\varepsilon$ to get $\delta > 0$ and bump data $B$, applies the induction hypothesis at tolerance $\delta$, and applies `stepB` inside $V$ (`lines 20-27`).
2. **Constructing the base test family $v(x) = b(x) \cdot \operatorname{orb}(w, \tau(x))$ (`lines 28-48`):** Write $m = l + 1$ (`m0.ne'`, `line 28`), invoke `stepA` at rank $m \le n$ to obtain $(\delta, b, \tau, K, B)$, and invoke `W l` at tolerance $\delta$ to obtain $w \in V$ (`lines 29-31`). Using `SmoothVectorOrbitMap.fam`, define $v(x) := b(x) \cdot \operatorname{orb}(w, \tau(x))$ (`lines 32-34`). When $b(x) = 0$, $v(x) = 0 \in V$; when $x \in \operatorname{supp}(b)$, `b1 x` gives $|b(x)| \le 1$ and $\tau(x) = j_E(c)$ with $\|c - 1\| \le K$, so $\operatorname{orb}(w, \tau(x))$ is a `jE`-right-translate of $w$ lying in $V$ (`lines 39-42`), and its $N$-th finite-difference seminorm satisfies $\operatorname{pN}_N(v(x)) \le \operatorname{pN}_N(w) |K|^N$ (`lines 43-48`).
3. **Absorbing an arbitrary smooth weight $\rho \in C^\infty(E_k^m; \mathbb{C})$ (`lines 49-54`):** Given `ContDiff R top rho`, the product $\tilde{b}(x) := \rho(x) b(x)$ is $C^\infty$ (`hrho.mul B.1`), compactly supported (`B.2.1.mul_left`), and supported inside $B$'s support domain (`tsupport_mul_subset_right`, `lines 49-50`). Applying `stepB` with bump $\tilde{b} = \rho \cdot b$ yields a smooth vector $w' \in V$ such that for all $p < m$, $g \in \mathrm{GL}_m(E_k)$, and $y$ with $y_\infty = 1$,
   $$\operatorname{co}_{X.c, p}(w')(X.j(j_E(g)) y) = (\rho(x_g) b(x_g)) \cdot \operatorname{co}_{X.c, p}(\operatorname{orb}(w, \tau(x_g)))(X.j(j_E(g)) y), \quad x_g := \operatorname{lastRow}_4(g).$$
   Using continuous $\mathbb{C}$-linearity of `co X.c p` (`(h1 k n X.c).clm p`, `lines 52-53`) to move the scalar $b(x_g)$ inside `co X.c p` rewrites the right-hand side as $\rho(x_g) \cdot \operatorname{co}_{X.c, p}(v(x_g))(X.j(j_E(g)) y)$.

---

### Proof 2: Finite-Adele Operator Intertwining and $\mathrm{GL}_n \times \mathrm{GL}_1$ Specialization (`FourierCoefficients`, `ConstantForm`, `TrivialExtension`)

*Step-by-step derivation:*
1. **Factoring infinite and finite components (`AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.FourierCoefficients:13-34`):** Rewriting right translation by $\tau(m, t')$ via `hCo.rt` (`lines 22-23`) and factoring $\operatorname{up}(g) = X.j(j_E(g_\infty)) \cdot X.j(j_E(g_\infty)^{-1} g)$ (`lines 26-27`, using $X.\iota = \operatorname{id}_k$), the product $y := X.j(j_E(g_\infty)^{-1} g) \cdot \tau(m, t')$ has trivial archimedean component $\operatorname{glInfiniteComponent}(y) = 1$ (`lines 28-29`). Since $\operatorname{lastRow}_4(g_\infty) = p_\infty \circ \operatorname{lastRow}_4(g)$ (`line 30`), applying `hfm` (commutation of $T$ with scalar relations holding across all $y_\infty = 1$) transfers `htop` from $w_0$ and $v$ to $T w_0$ and `cutoffFirstFactor` (`lines 31-33`).
2. **Trivial $\mathrm{GL}_1$ factor (`AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.ConstantForm:14-29`, `AutomorphicForms.GeneralLinear.Proofs.WeightedTestVectors.TrivialExtension:13-96`):** Because $\mathrm{GL}_1(k_v)$ is commutative (`gl_fin_one_mul_comm_3`, `TrivialExtension:37`), every right $\mathrm{GL}_1(\mathcal{O}_v)$-orbit in $\mathrm{GL}_1(k_v)/\mathrm{GL}_1(\mathcal{O}_v)$ is a singleton (`horb`, `TrivialExtension:48-57`), so the Hecke eigenvalues of the constant function $1$ match elementary symmetric polynomials of $\{1\}$ (`in_constantOneGLOne`, `ConstantForm:18`; `sat_one`, `TrivialExtension:46`), leaving the $\mathrm{GL}_n$ Satake multiset and Euler factor unchanged (`ten_singleton_one`, `ConstantForm:26`; `eul_one'`, `TrivialExtension:87`).

---

## 5. What we learn

1. **Single-vector synthesis of arbitrary $C^\infty$ archimedean multipliers inside a global cuspidal eigenspace (`SmoothWeight:49-54`).** In unequal-rank $\mathrm{GL}_n \times \mathrm{GL}_m$ ($m < n$) integrals, one cannot insert an external Epstein Schwartz function $\Phi(e_m g)$ without breaking Eulerian structure. `SmoothWeight.main` shows that once $v(x) = b(x) \operatorname{orb}(w, \tau(x))$ carries a fixed $C_c^\infty$ cutoff $b(x)$ vanishing near $0$, multiplying $b$ by *any* smooth weight $\rho \in C^\infty(E_k^m; \mathbb{C})$ (e.g., an archimedean Mellin/Gaussian weight or smooth partition-of-unity factor) is realized inside the closed cuspidal level-eigenspace $V \subset C_b(\mathrm{GL}_n(\mathbb{A}_k))$ by a single smooth automorphic form $w' \in V$, cleanly surviving finite-adele Hecke/level operators $T$ (`FourierCoefficients:13`).
2. **Unified $\mathrm{GL}_n \times \mathrm{GL}_m$ treatment of standard degree-$n$ $L$-functions ($m = 1$).** Pairing a $\mathrm{GL}_n$ cusp form ($n \ge 2$) with `constantOneGLOne` on $\mathrm{GL}_1$ (`ConstantForm`, `TrivialExtension`) specializes the unequal-rank $\mathrm{GL}_n \times \mathrm{GL}_m$ Rankin--Selberg apparatus directly to standard $L$-functions $L^S(s, \pi)$ without duplicating a separate $n \times 1$ archimedean test-vector theory.

---

## 6. Human sources

- H. Jacquet, I. I. Piatetski-Shapiro, and J. A. Shalika, *Rankin-Selberg convolutions*, American Journal of Mathematics 105 (1983), no. 2, pp. 367-464.
- H. Jacquet, *Archimedean Rankin-Selberg integrals*, in *Automorphic Forms and $L$-Functions II: Local Aspects*, Contemporary Mathematics, Vol. 489, American Mathematical Society, Providence, RI, 2009, pp. 57-172.
- I. N. Bernstein and A. V. Zelevinsky, *Representations of the group $GL(n, F)$, where $F$ is a local non-Archimedean field*, Russian Mathematical Surveys 31 (1976), no. 3, pp. 1-68; and J. N. Bernstein, *$P$-invariant distributions on $\mathrm{GL}(N)$ and the classification of unitary representations of $\mathrm{GL}(N)$ (non-Archimedean case)*, in *Lie Group Representations, II (College Park, Md., 1982/1983)*, Lecture Notes in Mathematics, Vol. 1041, Springer-Verlag, Berlin, 1984, pp. 50-102.

*Notes on attribution and novelty:*
- Realizing prescribed compactly supported smooth multipliers along the bottom mirabolic row inside the Kirillov/Whittaker realization of a generic representation goes back to Bernstein and Zelevinsky (1976) and Bernstein (1984) in the non-archimedean setting, and to Jacquet, Piatetski-Shapiro, and Shalika (1983, Section 7) and Jacquet (2009, Sections 2-5) at archimedean places.
- `TestVectorSmoothWeight.main` (`SmoothWeight:11`) adapts archimedean Kirillov multiplier synthesis directly to closed global bounded-continuous subspaces $V \subseteq C_b(\mathrm{GL}_n(\mathbb{A}_k))$ invariant under row-$n$ rational unipotents and archimedean right translation, avoiding local irreducible Hilbert/Fréchet decomposition.

---
