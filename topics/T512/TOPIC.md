# T512: `AlgebraicGeometry.BlowUps` --- Preservation of Closed-Immersion Projectivity Under Blow-Ups via Function-Field Ratio Charts and Boundary-Locus Elimination Lemmas

*Walkthrough written by `Gemini 4 Carbon at high effort`.*

## 1. What the topic builds and why

`T512` (`AlgebraicGeometry.BlowUps`, `9` files, `818` lines, `62` declarations, `0` axioms, `0` `sorry` tokens) builds the birational projectivity and boundary-locus engine connecting `AlgebraicGeometry.Flattening` (blow-ups and Chow's lemma) to the smooth-proper cohomology and correspondence chapters of `Results`. It proves three concrete scheme-theoretic deliverables over an arbitrary universe-polymorphic base field $k : \mathrm{Type}\ u$:

1. **Preservation of global $H$-projectivity under blow-ups** (`BlowUps.bp` at `AlgebraicGeometry.BlowUps.Main:11`): if $X$ and $X'$ are integral schemes, $g : X \to \operatorname{Spec} k$ is $H$-projective (i.e., factors as a closed immersion $i : X \hookrightarrow \mathbb{P}^n_k$ followed by $\mathbb{P}^n_k \to \operatorname{Spec} k$), and $b : X' \to X$ is the blow-up of $X$ along any ideal sheaf datum $J$, then $b \circ g : X' \to \operatorname{Spec} k$ is again $H$-projective ($X' \hookrightarrow \mathbb{P}^N_k$).
2. **Projective Chow covers of proper integral $k$-schemes** (`BlowUps.chow` at `AlgebraicGeometry.BlowUps.Main:13` and `BlowUps.cover` at `AlgebraicGeometry.BlowUps.BlowupCharts:27`): every proper integral $k$-scheme $W \to \operatorname{Spec} k$ admits a proper birational morphism $c : W' \to W$ from an integral $H$-projective $k$-scheme $W'$ that restricts to an isomorphism over a nonempty dense open $U \subseteq W$.
3. **Boundary-locus stability under iterated birational modifications** (`BlowUps.boundary_locus_properties` at `AlgebraicGeometry.BlowUps.BoundaryLocus:69`): tracks regularity of stalks, emptiness of the boundary interior, and open-isomorphism composition across towers $W'' \xrightarrow{\tau} W' \xrightarrow{c} W$ away from closed indeterminacy loci $S \subsetneq W$.

On the global route map (`out/MAP.md` Trunk E / Section 3.26--3.27 and `out/map/MAP_6.md`), `T512` is imported directly by two top-level `Results` proof modules in `T021`:
- `Results.AllFields.ProperCorrespondences.EliminationOfIndeterminacy` (which imports `BoundaryLocus`, `ClosedImmersionCharts`, `Generators`, `RatioCharts`, and `StandardCharts` to resolve rational maps/correspondences while staying inside the projective category), and
- `Results.Clauses.EtaleCohomology.SmoothProper.BlowupSequence` (which imports `AlgebraicGeometry.BlowUps.Main` to dominate smooth proper $k$-varieties by projective blow-up towers, feeding `Results.hasse_weil_smooth_proper` and `Results.weight_monodromy_theorem`).

---

## 2. The definitions

We inspect the actual Lean definitions in `AlgebraicGeometry.BlowUps.Defs` (`:13`--`56`) and `AlgebraicGeometry.BlowUps.BoundaryLocus` (`:11`--`14`), noting how `T512` bypasses invertible-sheaf tensor products in favor of function-field ratio charts.

- **`BlowUps.Gen`, `BlowUps.Ratio`, `BlowUps.Weak`, and `BlowUps.Strong`** (`AlgebraicGeometry.BlowUps.Defs:13, 16, 20, 24`):
  For an integral scheme $X$, morphism $g : X \to \operatorname{Spec} k$, and index type $\tau$:
  - `Gen g U t` (`:13`--`14`, for $U \subseteq X$ open and $t : \tau \to \Gamma(X, U)$) asserts that $\Gamma(X, U)$ is generated as a ring ($\operatorname{Subring.closure}(\dots) = \top$) by the image of $k = \Gamma(\operatorname{Spec} k, \top)$ together with $\{t(e) : e \in \tau\}$.
  - `Ratio x c U t` (`:16`--`18`, for a tuple $x : \tau \to K(X)$ in the function field `X.functionField`, a pivot index $c \in \tau$, a nonempty open $U \subseteq X$, and sections $t : \tau \to \Gamma(X, U)$) asserts $x(c) \ne 0$ and
    $$\forall e \in \tau,\quad \operatorname{germ}_{K(X)}(t(e)) \cdot x(c) = x(e) \quad \text{in } K(X)$$
    (so $t(e) = x(e) / x(c)$ as rational functions regular on $U$, and in particular $t(c) = 1$).
  - `Weak g x` (`:20`--`22`) asserts that **around every point** $p \in X$, there exist a pivot $c \in \tau$, a nonempty affine open neighborhood $U \ni p$, and regular sections $t : \tau \to \Gamma(X, U)$ satisfying both `Ratio x c U t` and `Gen g U t`.
  - `Strong g x W t` (`:24`--`29`, for an affine open family $W : \tau \to X.\mathrm{affineOpens}$ and $t : \forall c,\ \tau \to \Gamma(X, W_c)$) strengthens `Weak` by indexing the affine open cover globally by $\tau$ itself (`cover`: $\bigcup_{c \in \tau} W_c = X$), requiring exact principal-open intersections
    $$D_{W_c}\bigl(t(c, a)\bigr) = W_c \cap W_a \qquad \forall c, a \in \tau$$
    (`inter`, `:26`), ring generation `Gen g (W c) (t c)` (`gen`, `:27`), and function-field ratio alignment `Ratio x c (W c) (t c)` whenever $W_c \ne \emptyset$ (`ratio`, `:28`).
  *Comparison:* **New coordinate-free function-field packaging of projective embeddings.** Classically, a closed immersion $X \hookrightarrow \mathbb{P}^n_k$ is encoded by a very ample line bundle $\mathcal{L}$ and global sections $s_0, \dots, s_n \in \Gamma(X, \mathcal{L})$. On an *integral* scheme $X$, picking any nonzero rational trivialization identifies $s_0, \dots, s_n$ with a tuple $x_0, \dots, x_n \in K(X)$ whose pairwise ratios $t_{c, a} = x_a / x_c$ are regular on $W_c = X \cap \{X_c \ne 0\}$, satisfy $D_{W_c}(t_{c,a}) = W_c \cap W_a$, and generate $\mathcal{O}_X(W_c)$ over $k$! Splitting the stronger post-condition `Strong` (extracted from $X \hookrightarrow \mathbb{P}^n_k$) from the weaker pre-condition `Weak` (sufficient for a *proper* integral $k$-scheme to embed as a closed subscheme of $\mathbb{P}^{|\tau|-1}_k$!) makes Segre-like products trivial: multiplying $x : \tau \to K(X)$ by homogeneous ideal generators $G : \sigma \to K(X)$ in $K(X')$ immediately produces `Weak` on $X'$!

- **`BlowUps.Forms`, `ClosedImmersionIntoProj`, and `BlowUpPreservesProjective`** (`AlgebraicGeometry.BlowUps.Defs:31, 51, 54`):
  - `Forms x W J d G` (`:31`--`34`, for an ideal sheaf datum `J : X.IdealSheafData`, degree $d \in \mathbb{N}$, and tuple $G : \sigma \to K(X)$) asserts that on every nonempty chart $W_c$ ($c \in \tau$), there exist local sections $s : \sigma \to \Gamma(X, W_c)$ generating the ideal $J(W_c)$ (`Ideal.span (range s) = J.ideal (W c)`) and satisfying $\operatorname{germ}_{K(X)}(s_l) \cdot x(c)^d = G(l)$ in $K(X)$ (morally, $G_l$ are global sections of $\mathcal{I} \otimes \mathcal{O}_X(d)$ written in the function field!).
  - `ClosedImmersionIntoProj` (`:51`--`52`): for every proper integral $g : X \to \operatorname{Spec} k$ and finite $\tau$, `Weak g x` implies `FlatteningTheory.IsHProjective g` (i.e., $\exists n,\ i : X \hookrightarrow \mathbb{P}^n_k$ closed immersion over $\operatorname{Spec} k$).
  - `BlowUpPreservesProjective` (`:54`--`56`): for all integral schemes $X, X'$, $g : X \to \operatorname{Spec} k$, ideal sheaf datum $J$ on $X$, and morphism $b : X' \to X$, $\mathrm{IsHProjective}(g) \implies \mathrm{IsBlowup}(J, b) \implies \mathrm{IsHProjective}(b \circ g)$.
  *Precision flag on `[IsIntegral X] [IsIntegral X']`:* Notice that `BlowUpPreservesProjective` (`:54`) explicitly assumes `[IsIntegral X]` and `[IsIntegral X']`. Classically, the blow-up of *any* projective scheme (even reducible or non-reduced) along a finite-type ideal sheaf is projective (EGA II Prop. 8.1.4); here `BlowUpPreservesProjective` restricts to **integral** schemes (the case where $b$ is dominant outside the center; note if $J = 0$ then $X' = \emptyset$ is not integral, so `[IsIntegral X']` implicitly excludes blowing up the zero ideal!) because its proof routes entirely through the function fields $K(X) \hookrightarrow K(X')$, which is exactly the setting needed by `EliminationOfIndeterminacy` and `BlowupSequence`.

- **`BlowUps.off` and `BlowUps.preimageComplementClosed`** (`AlgebraicGeometry.BlowUps.BoundaryLocus:11, 13`):
  - `off U S hS` (`:11`) is the shrunk open subset $U \setminus S \subseteq W$ for $U \subseteq W$ open and $S \subseteq W$ closed.
  - `preimageComplementClosed c V` (`:13`) is the closed boundary locus $c^{-1}(W \setminus V) \subseteq W'$ of a morphism $c : W' \to W$ relative to an open $V \subseteq W$.

---

## 3. The main theorems

### Theorem 3.1 (Four-stage chart pipeline and preservation of $H$-projectivity under blow-ups)
- **Lean declarations:**
  - `BlowUps.out` (`AlgebraicGeometry.BlowUps.StandardCharts:147`, proving `ChartsOfProjective`)
  - `BlowUps.gen` (`AlgebraicGeometry.BlowUps.Generators:32`, proving `IdealGeneratorsOnCharts`)
  - `BlowUps.up` (`AlgebraicGeometry.BlowUps.RatioCharts:123`, proving `ChartsOfBlowUp`)
  - `BlowUps.in_` (`AlgebraicGeometry.BlowUps.ProjectivityCriterion:12`, proving `ClosedImmersionIntoProj`)
  - `BlowUps.blowUpPreservesProjective_of_charts` (`AlgebraicGeometry.BlowUps.Defs:58`) and `BlowUps.bp` (`AlgebraicGeometry.BlowUps.Main:11`)
- **Statement:**
  1. (`out`) Every integral $H$-projective $k$-scheme $g : X \to \operatorname{Spec} k$ ($X \hookrightarrow \mathbb{P}^n_k$) admits a finite index type $\tau \simeq \mathrm{Fin}(n+1)$ and a `Strong` function-field ratio-chart atlas $(x, W, t)$.
  2. (`gen`) On any locally Noetherian integral $k$-scheme $X$ equipped with a finite `Strong` atlas $(x, W, t)$, every ideal sheaf datum $J$ admits a finite index type $\sigma$, a twist degree $d \in \mathbb{N}$, and rational elements $G : \sigma \to K(X)$ satisfying `Forms x W J d G`.
  3. (`up`) Given `Strong g x W t`, `Forms x W J d G`, and an integral scheme $X'$ with blow-up charts `HasCharts J b` ($b : X' \to X$), there exists a function-field tuple $y : \tau \times \sigma \to K(X')$ (namely $y(c, l) = \varphi(x_c \cdot G_l)$ along $\varphi : K(X) \hookrightarrow K(X')$) satisfying $\mathrm{Weak}(b \circ g, y)$.
  4. (`in_`) Every **proper** integral $k$-scheme $g : Y \to \operatorname{Spec} k$ admitting a finite `Weak g x` family is $H$-projective (`IsHProjective g`, closed immersion $Y \hookrightarrow \mathbb{P}^{|\tau|-1}_k$).
  5. (`bp`) Consequently, `BlowUpPreservesProjective` holds across every universe $u$: for any integral schemes $X, X'$, $H$-projective $g : X \to \operatorname{Spec} k$, ideal sheaf datum $J$, and blow-up $b : X' \to X$ (`IsBlowup J b`), the composite $b \circ g : X' \to \operatorname{Spec} k$ is $H$-projective.

### Theorem 3.2 (Chow's lemma cover and boundary-locus composition lemmas)
- **Lean declarations:**
  - `BlowUps.blowup` and `BlowUps.cover` (`AlgebraicGeometry.BlowUps.BlowupCharts:17, 27`)
  - `BlowUps.chow` (`AlgebraicGeometry.BlowUps.Main:13`)
  - `BlowUps.boundary_locus_properties` (`AlgebraicGeometry.BlowUps.BoundaryLocus:69`)
- **Statement:**
  1. (`chow`, `cover`) `FlatteningTheory.HeadChowNoeth` holds: for every proper integral $k$-scheme $g : W \to \operatorname{Spec} k$, there exist an integral scheme $W'$, a proper morphism $c : W' \to W$ such that $c \circ g$ is $H$-projective, and a nonempty open $U \subseteq W$ such that $c|_U : c^{-1}(U) \xrightarrow{\sim} U$ is an isomorphism and $c^{-1}(U)$ is dense in $W'$.
  2. (`boundary_locus_properties`) For integral schemes $W, W'$, morphism $c : W' \to W$ restricting to an isomorphism over a nonempty open $U \subseteq W$, and proper closed subset $S \subsetneq W$, setting $V = U \setminus S$ (`off U S hS`) and $B = c^{-1}(W \setminus V)$ (`preimageComplementClosed c V`):
     - $V$ is nonempty, $c|_V$ is an isomorphism, and $\operatorname{int}(B) = \emptyset$;
     - if all stalks $\mathcal{O}_{W, w}$ ($w \in V$) are regular local rings, then all stalks $\mathcal{O}_{W', p}$ ($p \notin B$) are regular local rings;
     - for any further integral modification $\tau : W'' \to W'$ that is an isomorphism over an open $U' \supseteq W' \setminus B$, the composite $\tau \circ c$ is an isomorphism over $V$ with $(\tau \circ c)^{-1}(V)$ dense in $W''$.

---

## 4. The proofs, worked through

### 4.1 Proof of `BlowUps.bp` (`Defs`, `BlowupCharts`, `StandardCharts`, `Generators`, `RatioCharts`, `ClosedImmersionCharts`, `ProjectivityCriterion`, `Main`)

*Conceptual idea:* In textbook algebraic geometry (Hartshorne II.7.17), proving that the blow-up $b : X' \to X$ of a projective variety $X \hookrightarrow \mathbb{P}^n_k$ is projective requires building the invertible sheaf $b^*\mathcal{O}_X(d) \otimes \mathcal{O}_{X'}(1)$, proving $\mathcal{I} \otimes \mathcal{O}_X(d)$ is globally generated by Serre's theorem for $d \gg 0$, and embedding $\operatorname{Proj}(\bigoplus_{m \ge 0} \mathcal{I}^m)$ into $\mathbb{P}^n_k \times_k \mathbb{P}^r_k \hookrightarrow \mathbb{P}^{(n+1)(r+1)-1}_k$ via the Segre embedding. Formalizing graded Rees algebras, twisting sheaves, and Serre global generation from scratch in Lean's scheme library would take thousands of lines. Instead, `T512` executes the *exact algebraic content* of $\mathcal{I}(d)$ global generation + Segre coordinates directly inside the **function fields** $K(X) \hookrightarrow K(X')$ in `818` lines!

Let us trace all five steps in order:
1. **Top-level assembly and properness (`blowUpPreservesProjective_of_charts` at `AlgebraicGeometry.BlowUps.Defs:58`--`72`, `blowup` at `AlgebraicGeometry.BlowUps.BlowupCharts:17`--`25`):**
   - Given `IsHProjective g` ($g = i \circ \pi$ with $i : X \hookrightarrow \mathbb{P}^n_k$ closed immersion), $g$ is automatically proper (`IsProper g`) and locally of finite type over the field $k$, hence $X$ is locally Noetherian (`IsLocallyNoetherian X`, `:63`).
   - `BlowUps.blowup` (`BlowupCharts:17`--`25`) discharges the modular hypothesis `HeadBlowup` from `AlgebraicGeometry.Flattening`, showing that any blow-up `IsBlowup J b` on locally Noetherian $X$ has standard affine Rees-ratio charts (`hc : HasCharts J b`) and is **proper** (`IsProper b` at `Defs:65`--`67`, hence $\mathrm{IsProper}(b \circ g)$!).
   - With $\mathrm{IsProper}(b \circ g)$ and `IsLocallyNoetherian X` in hand, `:68`--`71` pipes $(X, g) \xrightarrow{\text{out}} (x, W, t) \xrightarrow{\text{gen}} (d, G) \xrightarrow{\text{up}} y \xrightarrow{\text{in\_}} \mathrm{IsHProjective}(b \circ g)$.
2. **Step 1 --- Extracting a `Strong` ratio atlas from $X \hookrightarrow \mathbb{P}^n_k$ (`BlowUps.out` and `StandardCharts.strong` at `AlgebraicGeometry.BlowUps.StandardCharts:100`--`162`):**
   - Let $\mathcal{A} = \mathbb{Z}[X_0, \dots, X_n]$ (`homogeneousSubmodule (Fin (n+1)) (ULift Z)`), so $\mathbb{P}^n_k = \operatorname{Spec} k \times_{\operatorname{Spec}\mathbb{Z}} \operatorname{Proj}\mathcal{A}$, and let $q : X \to \operatorname{Proj}\mathcal{A}$ be the second projection of $i : X \hookrightarrow \mathbb{P}^n_k$ (`:106`).
   - Set $W_c = q^{-1}(D_+(X_c))$ (affine open since $q$ is an affine morphism, `:107`--`112`) and $t(c, a) = q^*(X_a / X_c) \in \Gamma(X, W_c)$ (`frac`, `:113`--`114`). Since $\bigcup_{c=0}^n D_+(X_c) = \operatorname{Proj}\mathcal{A}$, the generic point $\eta_X$ lies in $W_{c_0}$ for some $c_0$ (`ho` at `:110`); define $x(e) = \operatorname{germ}_{\eta_X}(t(c_0, e)) \in K(X)$ (`:116`).
   - Then: (a) $D_{W_c}(t(c, a)) = q^{-1}(D_+(X_c) \cap D_+(X_a)) = W_c \cap W_a$ (`basicOpen_frac`, `:37` and `:117`); (b) every degree-$0$ localized element of $\mathcal{A}_{(X_c)}$ lies in $\mathbb{Z}[X_0/X_c, \dots, X_n/X_c]$ (`closure_frac`, `:55`--`79`), and because $i$ is a closed immersion into the affine pushout $\operatorname{Spec} k \times \operatorname{Spec}\mathcal{A}_{(X_c)}$, $k$ and $\{t(c, a)\}_{a}$ generate $\Gamma(X, W_c)$ as a ring (`gen_of`, `:14`--`31` and `:119`--`128`); and (c) on $W_c \cap W_{c_0}$, $(X_e / X_c)(X_c / X_{c_0}) = X_e / X_{c_0}$ transfers via `germ_awayMap` (`:81`--`90`) to $\operatorname{germ}(t(c, e)) \cdot x(c) = x(e)$ in $K(X)$, with $x(c) \ne 0$ since $t(c, c) = 1 \ne 0$ (`:129`--`142`).
3. **Step 2 --- Twisting local ideal generators across charts (`BlowUps.gen` and `gen_ext` at `AlgebraicGeometry.BlowUps.Generators:11`--`53`):**
   - Because $X$ is locally Noetherian and $\tau$ is finite, on each nonempty affine chart $W_a$ the ideal $J(W_a)$ is finitely generated by a finite set $S_a \subset \Gamma(X, W_a)$ (`:34`--`37`).
   - Take the disjoint union $\sigma = \sum_{a : W_a \ne \emptyset} S_a$. For every pair $(c, (a, j))$ with $j \in S_a$, $W_c \cap W_a = D_{W_c}(t(c, a))$ is a principal localization of $\Gamma(X, W_c)$! Therefore (`gen_ext` at `:11`--`30`), the restriction $j|_{W_c \cap W_a} \in J(D_{W_c}(t(c, a))) = J(W_c)_{t(c, a)}$ can be cleared by *some* power $t(c, a)^{m_{c,a,j}}$ into an element of $J(W_c)$ (and hence by any larger exponent $d \ge m_{c,a,j}$ after multiplying by $t(c, a)^{d - m}$!).
   - Since $\tau' \times \sigma$ is **finite**, `Set.finite_range m` has a uniform upper bound $d \in \mathbb{N}$ (`:42`)! Setting $G(a, j) = \operatorname{germ}_{K(X)}(j) \cdot x(a)^d \in K(X)$ (`:43`), for every nonempty chart $W_c$ and every $l = (a, j) \in \sigma$, there exists $s_l \in J(W_c)$ with
     $$\operatorname{germ}(s_l) = \operatorname{germ}(j) \cdot \operatorname{germ}(t(c, a))^d \implies \operatorname{germ}(s_l) \cdot x(c)^d = \operatorname{germ}(j) \cdot \bigl(\operatorname{germ}(t(c, a)) x(c)\bigr)^d = \operatorname{germ}(j) \cdot x(a)^d = G(l)!$$
     Moreover, when $a = c$ ($x(c) \ne 0$), $\operatorname{germ}(s_{c, j}) = \operatorname{germ}(j)$ forces $s_{c, j} = j \in S_c$, so $\{s_l : l \in \sigma\}$ spans all of $J(W_c)$ (`:48`--`52`)! (This 20-line argument replaces Serre's $\mathcal{I}(d)$ global generation theorem completely!)
4. **Step 3 --- Segre-blowup ratio charts in $K(X')$ (`BlowUps.up` at `AlgebraicGeometry.BlowUps.RatioCharts:123`--`172`):**
   - On each affine chart $W_c$ with generators $\{s_l\}_{l \in \sigma}$ of $J(W_c)$, the blow-up $b : X' \to X$ is covered over $W_c$ by open immersions $\mathrm{ch}_{c, m} : \operatorname{Spec}\bigl(\mathrm{blowupAlg}(J(W_c), s_m)\bigr) \hookrightarrow X'$ for $s_m \ne 0$ (`key` at `:125`--`139`, using `ne0` `:12`).
   - Because $W_c$ and $X'$ are integral, $\mathrm{blowupAlg}(J(W_c), s_m) = \Gamma(X, W_c)[J(W_c) / s_m] \subseteq \Gamma(X, W_c)_{s_m}$ is an integral domain whose generic point $(0)$ maps to $\eta_X$ (`inj`, `dom`, `gen` at `:18`--`24`, `:106`--`113`), so $b(\eta_{X'})$ specializes to (hence equals) $\eta_X$, inducing a field homomorphism $\varphi : K(X) \to K(X')$ compatible with restriction of sections (`pull` at `:94`--`104` and `:145`).
   - Define the product tuple $y : \tau \times \sigma \to K(X')$ by
     $$y(e_1, e_2) = \varphi\bigl(x(e_1) \cdot G(e_2)\bigr).$$
   - Around any point $p = \mathrm{ch}_{c, m}(z) \in X'$, let $U' = \mathrm{ch}_{c, m}(\top) \subseteq X'$ (affine open) and let $q_l = s_l / s_m \in \mathrm{blowupAlg}(J(W_c), s_m)$, which together with $\Gamma(X, W_c)$ generate $\mathrm{blowupAlg}(J(W_c), s_m)$ as a ring (`gens`, `:26`--`52`). Setting $T(e_1, e_2) = \psi(t(c, e_1) \cdot q_{e_2}) \in \Gamma(X', U')$:
     - Since $t(c, c) = 1$ and $q_m = 1$, $k \cup \{T(e_1, e_2)\}_{\tau \times \sigma}$ generates $\Gamma(X', U')$ as a ring (`top` at `:54`--`71` and `:170`--`171`, since $(c, e_2)$ recovers $q_{e_2}$ and $(e_1, m)$ recovers $t(c, e_1)$!).
     - And in $K(X')$, multiplying $\operatorname{germ}(T(e_1, e_2))$ by the pivot $y(c, m) = \varphi(x(c) \cdot G(m)) = \varphi(x(c)^{d+1} s_m) \ne 0$ gives (`:165`--`169`):
       $$\varphi\bigl(t(c, e_1)\bigr)\,\varphi\bigl(s_{e_2} / s_m\bigr)\,\varphi\bigl(x(c) \cdot s_m x(c)^d\bigr) = \varphi\bigl((t(c, e_1) x(c)) \cdot (s_{e_2} x(c)^d)\bigr) = \varphi\bigl(x(e_1) \cdot G(e_2)\bigr) = y(e_1, e_2),$$
       proving $\mathrm{Weak}(b \circ g, y)$!
5. **Step 4 --- Properness + `Weak` $\implies$ closed immersion into $\mathbb{P}^N_k$ (`BlowUps.in_` at `AlgebraicGeometry.BlowUps.ProjectivityCriterion:12`--`85` and `ClosedImmersionCharts:10`--`125`):**
   - Enumerate the finite nonempty index type as $\tau \simeq \mathrm{Fin}(N + 1)$ (`:15`--`19`). For each $p \in Y$, `Weak` gives an affine open $U_p \ni p$, pivot $c_p \in \tau$, and sections $t_p : \tau \to \Gamma(Y, U_p)$ with $t_p(c_p) = 1$ (`h1` at `:22`--`25`), defining a homogeneous-localization ring map $\psi_p : \mathbb{Z}[X_0, \dots, X_N]_{(X_{e(c_p)})} \to \Gamma(Y, U_p)$ sending $X_{e(a)} / X_{e(c_p)} \mapsto t_p(a)$ (`lft`, `:29`--`34`).
   - Why do the induced affine chart maps $q_p : U_p \to D_+(X_{e(c_p)}) \hookrightarrow \operatorname{Proj}\mathbb{Z}[X_0, \dots, X_N]$ glue across *all* overlaps $U_a \cap U_b$, when $U_a$ and $U_b$ come from different pivots $c_a \ne c_b$? Look at `glue` (`ClosedImmersionCharts:57`--`66`) and `chartLift_eq` (`:83`--`102`): because $Y$ is **integral** (hence reduced, and $\operatorname{Spec} K(Y) \to U_p \hookrightarrow Y$ is dominant!) and $\operatorname{Proj}\mathbb{Z}[X_0, \dots, X_N]$ is **separated**, two morphisms on $U_a \cap U_b$ agree as soon as they agree at the generic point $\operatorname{Spec} K(Y)$! And over $K(Y)$, both $\psi_a$ and $\psi_b$ factor through homogeneous scaling $X_{e(d)} \mapsto x(d) \in K(Y)^\times \cup \{0\}$ (`scale` at `ClosedImmersionCharts:115` and `hψ` at `ProjectivityCriterion:35`--`41`), where `chartLift_eq` proves agreement on $D_+(X_{e(c_a)} X_{e(c_b)})$!
   - Combining $g : Y \to \operatorname{Spec} k$ and the glued morphism $q : Y \to \operatorname{Proj}\mathbb{Z}[X_0, \dots, X_N]$ gives $i : Y \to \mathbb{P}^N_k$ over $\operatorname{Spec} k$ (`:54`). Since $g = i \circ \pi$ is **proper** and $\mathbb{P}^N_k \to \operatorname{Spec} k$ is separated, $i$ is proper (`IsProper.of_comp` at `:59`)!
   - Finally, how do we know $i : Y \to \mathbb{P}^N_k$ is a **closed immersion**, when $U_p \to D_+(X_{e(c_p)})_k$ is a closed immersion into $D_+(X_{e(c_p)})_k$ (`closed_of_gen` at `ClosedImmersionCharts:10`--`25`, using `Gen g U_p t_p`), *not* yet knowing $U_p = i^{-1}(D_+(X_{e(c_p)})_k)$? Look at `ClosedImmersionCharts.fibre` (`:27`--`41`) and `closed_of_charts` (`:43`--`55`): because $U_p$ is **dominant** in integral $Y$ and $m_p : U_p \hookrightarrow Q_p = D_+(X_{e(c_p)})_k$ is a **closed immersion** (hence has closed image!), pulling $i$ back along the open immersion $Q_p \hookrightarrow \mathbb{P}^N_k$ gives a section $s : U_p \to Y \times_{\mathbb{P}^N_k} Q_p = i^{-1}(Q_p)$ that is **both dominant and a closed immersion**, hence **surjective**! Thus $U_p$ automatically equals the full preimage $i^{-1}(Q_p)$ (`fibre`), making $i$ injective, closed (by properness), and stalk-surjective, hence a closed immersion (`closed_of_charts`)!

### 4.2 Proof of `BlowUps.cover` and `BlowUps.boundary_locus_properties` (`BlowupCharts`, `BoundaryLocus`)

1. **`BlowUps.chow` (`Main:13`) and `BlowUps.cover` (`BlowupCharts:27`--`32`):**
   `FlatteningTheory.Chow.headNoeth` proves Noetherian Chow's lemma (`HeadChowNoeth`); `BlowUps.cover` unpacks `hC k W g` for any proper integral $g : W \to \operatorname{Spec} k$ to extract an integral scheme $W'$, proper morphism $c : W' \to W$ with $c \circ g$ $H$-projective, and nonempty open $U \subseteq W$ with `IsIso (c |_ U)` and $c^{-1}(U)$ dense in $W'$.
2. **`BlowUps.boundary_locus_properties` (`BoundaryLocus:69`--`83`):**
   - Because $W$ is integral (hence irreducible), removing any proper closed subset $S \subsetneq W$ from a nonempty open $U \subseteq W$ leaves a nonempty open $V = U \setminus S$ (`off_nonempty`, `:30`--`32`).
   - Restricting an open isomorphism `IsIso (c |_ U)` to $V \subseteq U$ remains an isomorphism (`iso_of_le`, `:34`--`39`), so $c^{-1}(V)$ is nonempty open in integral $W'$, hence dense (`dense_pre`, `:41`--`45`), meaning the closed boundary $B = W' \setminus c^{-1}(V)$ has empty interior (`interior_boundaryLocus_eq_empty`, `:47`--`50`).
   - At every $p \in W' \setminus B = c^{-1}(V)$, `iso_stalk` (`:52`--`56`) shows $c_p^\# : \mathcal{O}_{W, c(p)} \xrightarrow{\sim} \mathcal{O}_{W', p}$ is a ring isomorphism, transporting regular local rings (`regular_off`, `:58`--`61`).
   - If $\tau : W'' \to W'$ is a further integral modification isomorphic over $U' \supseteq W' \setminus B = c^{-1}(V)$, then $\tau|_{c^{-1}(V)}$ and $c|_V$ are both isomorphisms, so $(\tau \circ c)|_V = \tau|_{c^{-1}(V)} \circ c|_V$ is an isomorphism with dense preimage (`iso_comp`, `:63`--`67`).

---

## 5. What we learn

1. **Bypassing Rees-algebra twisting sheaves via generic-point ratio charts (`Strong` / `Weak` / `Forms`):** Formalizing projectivity of blow-ups on integral schemes does not require constructing $\mathcal{O}_X(d) \otimes \mathcal{I}$, $\operatorname{Proj}(\bigoplus \mathcal{I}^m)$, or the Segre product $\mathbb{P}^n \times \mathbb{P}^r$: clearing denominators across the finitely many pairs of principal chart overlaps $W_c \cap W_a = D_{W_c}(t_{c,a})$ in $K(X)$ (`BlowUps.gen`, 20 lines) and multiplying function-field ratios $y_{c, l} = \varphi(x_c G_l) \in K(X')$ (`BlowUps.up`, 50 lines) produces all homogeneous coordinates of the Segre-blowup embedding directly inside $K(X')$.
2. **Automatic preimage saturation from dominance + closed immersion (`ClosedImmersionCharts.fibre`):** Normally, proving a morphism $i : Y \to P$ is a closed immersion from local affine charts $U_p \subseteq Y$ requires knowing in advance that $U_p = i^{-1}(Q_p)$ for an open cover $\{Q_p\}$ of $P$. Lemma `fibre` (`AlgebraicGeometry.BlowUps.ClosedImmersionCharts:27`) observes that when $Y$ is integral and $i$ is separated, *any* open $U_p \subseteq Y$ mapping into an open $Q_p \subseteq P$ via a **closed immersion** $m_p : U_p \hookrightarrow Q_p$ is automatically saturated ($U_p = i^{-1}(Q_p)$), because $U_p \to i^{-1}(Q_p)$ is simultaneously dominant and a closed embedding, hence surjective!

---

## 6. Human sources

- Alexander Grothendieck and Jean Dieudonne, *Elements de geometrie algebrique. II. Etude globale elementaire de quelques classes de morphismes*, Publications Mathematiques de l'IHES **8** (1961), 5--222 (Theoreme 5.6.1 for Chow's lemma, formalized via `BlowUps.chow` / `BlowUps.cover`, and Section 8.1 / Proposition 8.1.4 on projectivity of blow-ups of projective schemes).
- Robin Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics, vol. 52, Springer-Verlag, New York, 1977 (Chapter II, Proposition 7.13, Theorem 7.17, and Exercise II.7.14(b) on closed immersions of blow-ups of projective varieties into $\mathbb{P}^N_k$, and Exercise II.4.10 on Chow's lemma).
- Function-field ratio-chart factorization (`BlowUps.Strong`, `BlowUps.Weak`, `BlowUps.Forms`) and the dominant-pullback saturation criterion `BlowUps.ClosedImmersionCharts.fibre` / `closed_of_charts`: **none found** as standalone published formulations (searched: `function field ratio charts blowup preserves closed immersion into projective space without ample sheaves`; `dominant open cover closed immersion into open subscheme implies global closed immersion proper`).

---
