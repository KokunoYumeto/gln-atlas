# T278: `GaussianModel.SteinbergForms.Variety`

*Model attribution:* `Gemini 4 Carbon at high effort`.

## 1. What the topic builds and why

`GaussianModel.SteinbergForms.Variety` (`86` files, `10,186` lines, `1,341` declarations) constructs the abstract biscaled jet-cell and continuous-rank synthetic variety category underlying the entire higher-rank Steinberg-form engine `GaussianModel.SteinbergForms` (`out/MAP.md`, Trunk B / `GaussianModel` higher-rank Steinberg and reciprocity-cover tower, and `out/map/MAP_2.md`).

Whereas `T008` (`GaussianModel.SteinbergRankThree`) builds continuous-rank linear-system geometry over a one-parameter width scale for rank-$3$ Steinberg surfaces, higher-rank Steinberg uniformizations over two-factor $\ell$-adic Drinfeld half-spaces $\Omega^{m+1} \times \Omega^{m+1}$ (`T428` `HalfSpace`, `T318` `Lamination`, `T189` `Deformation`) require **two independent width scales** `Width := Fin 2 -> R` on a $2m$-dimensional locally compact group `DimGroup`. `T278` axiomatizes and develops:
1. the biscaled Stieltjes jet-order calculus (`Cell G`, `DimGroup.jets`, `Cell.area`, `InGraphs`);
2. continuous-rank linear-system frames and synthetic varieties (`Frame`, `Variety`, star configurations `IsStar`);
3. generic branches `v : S.Var`, their continuous-rank function fields `v.field` with $G$-translation action `v.act` (`FunctionField`), linear-system pads $\mathtt{v.pad}(T, \alpha)$, additive width grading `HasWidth`, and asymptotic hull lower bounds (`Stars`);
4. zero algebraic-entropy growth of direct and opposite powers $(\mathrm{sys}\ \top\ A)^m$ and $(\mathrm{sys}\ A\ \bot)^m$ (`Entropy`, proving `NoEntropy v.const A`); and
5. scaling-symmetric rational ground fields (`RationalFrames`) and ultrapower base change of framed function algebras (`BaseChange`).

Downstream, `T278` is imported directly by `11` sibling `SteinbergForms` topics (`T102` `Cycles` `27` edges, `T140` `HodgeMetric` `26`, `T214` `Frames` `25`, `T186` `FactorTheorem` `16`, `T336` `Model` `16`, `T114` `Descent` `8`, `T318` `Lamination` `8`, `T240` `Minors` `6`, `T083` `Canonical` `4`, `T158` `Crossing` `4`, `T189` `Deformation` `2`), sitting in the transitive import closure of `23` of the `29` `Results.*` theorems (feeding `SteinbergForms.TrueCovers` $\to$ `AutomorphicForms.GeneralLinear` and `Reciprocity`).

## 2. The definitions

- **`SteinbergForms.Width`, `DimGroup`, `Cell`, `Cell.area`, and `DimGroup.thin`** (`GaussianModel.SteinbergForms.Variety.Cell.Defs:8`, `17`, `38`, `158`, `204`):
  `Width` (`line 8`) is $\mathrm{Fin}\ 2 \to \mathbb{R}$, with `w.Pos` meaning $w_0 > 0 \land w_1 > 0$. `DimGroup` (`line 17`) extends a locally compact `HaarGroup` $G$ by a positive half-dimension $m \in \mathbb{N}_{>0}$, defining box volume $G.\mathrm{vol}(w) = w_0^m w_1^m$ (`line 27`), 1D Stieltjes order measure $d(\max(a, 0)^m)$ (`order`, `line 29`), product width measure `orders` (`line 32`), and total jet measure `G.jets = volume.prod G.orders` on $G \times \mathrm{Width}$ (`line 34`). A `Cell G` (`line 38`) is an open, precompactly bounded subset $\psi \subseteq G \times \mathrm{Width}$ contained in $\{a \mid a.\mathrm{Pos}\}$ and downward-closed from its closure (`(u, a) \in cl(\psi) \land 0 < b_i < a_i \implies (u, b) \in \psi`). `Cell G` forms a distributive lattice with empty bottom $0$, left/right $G$-translations, componentwise width scaling $t \bullet \psi$, and residual cell subtraction $C - A = \{(u, b) \mid b.\mathrm{Pos} \land \exists a.\mathrm{Pos},\, (u, a) \notin A \land (u, a + b) \in C\}$ (`instSub`, `line 110`). Its jet volume is $\mathrm{area}(\psi) = G.\mathrm{jets.real}(\psi)$ (`line 158`), its coordinate supremum is $\mathrm{peak}(\psi)_i = \sup_{(u, a) \in \psi} a_i$ (`line 160`), and `G.thin` (`line 204`) is the filter of non-empty cells whose $G$-support shrinks to $1_G$ and whose peak shrinks to $0$.
  *Comparison with classical notion (new continuous biscaled jet-order calculus):* In classical algebraic geometry on a $2m$-fold $X_0 \times X_1$, vanishing of a section to order $k = (k_0, k_1) \in \mathbb{N}^2$ at $x$ imposes $\binom{m+k_0-1}{m} \binom{m+k_1-1}{m} \sim \frac{k_0^m k_1^m}{(m!)^2}$ conditions. `Cell G` replaces discrete Taylor-order ideals $\mathfrak{m}_x^k$ by continuous downward-closed profiles $(u, a) \in G \times \mathbb{R}_{>0}^2$ measured by $du \otimes d(a_0^m) \otimes d(a_1^m)$!

- **`SteinbergForms.Frame`, `Frame.D`, `Frames.Fits`, `Frames.IsStar`, and `Variety`** (`GaussianModel.SteinbergForms.Variety.Defs:12`, `73`, `86`, `91`, `101`):
  Over a complete tensor world $\Omega$ ($[\mathtt{Tensor}\ \Omega]\ [\mathtt{Complete}\ \Omega]$) and a $G$-set $P$, a $\mathtt{Frame}(\Omega, G, P)$ (`Defs:12`) consists of a continuous-rank subobject $\mathtt{space} : \Omega.\mathrm{Sub}\ \mathrm{Unit}$ of rank $\mathrm{rk}(\mathrm{space}) = \mathrm{unit} \cdot G.\mathrm{vol}(\mathrm{width})$ (`width.Pos`, `unit > 0`), countable site support `sites`, and point-cell vanishing kernels $\mathtt{K} : P \to \mathrm{Cell}\ G \to \Omega.\mathrm{Sub}\ \mathrm{Unit}$ satisfying $K(x, 0) = \mathrm{space}$, $K(x, \psi \sqcup \varphi) = K(x, \psi) \sqcap K(x, \varphi)$, $G$-equivariance $K(g \cdot x, \psi) = K(x, \psi.\mathrm{about}\ g)$, and the **jet-excess upper bound** $\mathrm{exc}(K(x, \psi), K(x, \varphi)) \le \mathrm{unit} \cdot (\mathrm{area}(\varphi) - \mathrm{area}(\psi))$ for $\psi \le \varphi$. For two frames $T, T'$, $\mathtt{T.D}(T', \psi)$ (`line 73`) is the diagonal Leibniz-graph kernel $\mathrm{space}_T \sqcap \mathrm{space}_{T'} \sqcap \bigsqcap_{\mathrm{InGraphs}(\psi, A, B)} (K_T(x, A) \sqcap \mathrm{space}_{T'} \sqcup \mathrm{space}_T \sqcap K_{T'}(x, B))$.
  $\mathtt{Variety}(\Omega, G, P)$ (`line 101`) equips a frame collection (`bound >= 1`, compact `nhd \in N(1_G)`) with:
  1. existence of frames of every positive width, closed under $G$-translation and `Perm Site` (`lines 105-107`);
  2. **exact jet-excess equality** $\mathrm{exc}(T.\mathrm{space}, T.K(x, \psi)) = T.\mathrm{unit} \cdot \mathrm{area}(\psi)$ whenever $\mathtt{Fits}(T, \psi)$ ($\mathrm{supp}(\psi) \subseteq \mathrm{nhd}$ and $\mathrm{bound} \cdot \mathrm{peak}(\psi) \le T.\mathrm{width}$, `line 108`);
  3. Leibniz layer/covering inclusions (`le_layer`, `le_D_sup_of_cover`, `lines 109-115`), multi-point grid separation (`grids`, `line 116`), connectedness $\bigsqcap_{s \in \mathbb{R}} T.K(x, s \bullet \psi) = \bot$ (`line 119`), two-sided star-product excess bounds (`star_le`, `lists`, `lines 120-130`), and finite box approximation (`boxed`, `line 131`).
  *Comparison with classical notion (variant -- synthetic variety defined purely by linear systems and continuous Newton-Okounkov jet volumes, flag):* Despite the name `Variety`, `SteinbergForms.Variety` has **no** Zariski topological space, **no** structure sheaf of commutative rings, and **no** local polynomial charts: a "variety" is presented entirely through its family of global linear systems `T.space` (analogous to $H^0(X, \mathcal{L}_w)$ as $w \in \mathbb{R}_{>0}^2$ varies) and their jet-vanishing kernels $\mathtt{T.K}(x, \psi)$, where `exc_K` plays the role of full jet generation / asymptotic Riemann-Roch + Newton-Okounkov volume!

- **`Variety.Var`, `Var.act`, `Var.pad`, `Var.HasWidth`, and `RationalField.Symmetric`** (`GaussianModel.SteinbergForms.Variety.FunctionField:46`; `Variety.Stars.Defs:11`, `32`; `Variety.RationalFrames.Defs:41`):
  A branch `v : S.Var` pairs a ground datum with a generic basepoint `v.pt \in P`, constant subfield `v.const`, and generated function field $v.\mathrm{field} \le \Omega$ admitting a continuous $G$-action `v.act` (`FunctionField:46`) fixing `v.const` and mapping $T.K(v.\mathrm{pt}, \psi) \mapsto T.K(g \cdot v.\mathrm{pt}, \psi)$. For $T \in \mathrm{Frame}$ and $\alpha \in \mathrm{Cell}\ G$, $\mathtt{v.pad}(T, \alpha) : \mathrm{Sys}\ \Omega$ (`Stars.Defs:11`) is the linear system $\mathtt{sys}(T.\mathrm{space}, T.K(v.\mathrm{pt}, \alpha))$; `v.HasWidth X w` (`line 32`) means $X = \prod_{i \in \iota} v.\mathrm{pad}(L_i, \alpha_i)$ with $\sum_i (L_i.\mathrm{width} + 2\,\mathrm{bound} \cdot \mathrm{peak}(\alpha_i)) \le w$. For a symmetry group $\Phi$, `R.Symmetric F` (`RationalFrames.Defs:41`) equips a ground field $F$ with $\Phi$-equivariant frame homomorphisms $\mathtt{sym}(\varphi)$ intertwining $\mathtt{R.act}(\varphi)$ with width-rescaled cells $\mathtt{(R.scaling\ \varphi).app}(\psi)$.

## 3. The main theorems

- **Theorem 3.1 (Pad size/rank identities, additive width grading, and thin-cell hull lower bounds)**
  `SteinbergForms.Variety.Var.size_pad`, `rank_pad`, `over_pad`, `HasWidth.mul`, and `HasWidth.pow` (`GaussianModel.SteinbergForms.Variety.Stars.Defs:17`, `19`, `24`, `58`, `63`), together with `StarAt.le_hull` and `le_hull_pad` (`GaussianModel.SteinbergForms.Variety.Stars:18`, `23`)

  *Statement:* Let $S : \mathrm{Variety}\ \Omega\ G\ P$ and $v : S.\mathrm{Var}$.
  1. For every frame $T$ and cell $\alpha$ with $\mathtt{S.Fits}(T, \alpha)$ and $\alpha \ne 0$ (and $T \in v.\mathrm{frames}$),
     $$\mathrm{size}(v.\mathrm{pad}(T, \alpha)) = T.\mathrm{unit} \cdot G.\mathrm{vol}(T.\mathrm{width}), \qquad \mathrm{rank}(v.\mathrm{pad}(T, \alpha)) = T.\mathrm{unit} \cdot \mathrm{area}(\alpha),$$
     $(v.\mathrm{pad}(T, \alpha)).\mathrm{Over}(v.\mathrm{const}, v.\mathrm{field})$, and `HasWidth` satisfies $v.\mathrm{HasWidth}(X, w) \land v.\mathrm{HasWidth}(Y, w') \implies v.\mathrm{HasWidth}(X \cdot Y, w + w')$ and $v.\mathrm{HasWidth}(X^n, n w)$.
  2. (`StarAt.le_hull`): For any star configuration $\mathtt{v.StarAt}(T, L, \alpha)$ of total width $w = T.\mathrm{width} + \sum_i L_i.\mathrm{width}$ and any $\varepsilon > 0$, eventually along $\beta \in G.\mathrm{thin}$, for all $\Lambda \ge 0$,
     $$\min\bigl(\Lambda, G.\mathrm{vol}(w)\bigr) - G.\mathrm{slack}\Bigl(w,\,S.\mathrm{bound} \cdot \sum_i \mathrm{peak}(\alpha_i)\Bigr) - \varepsilon \le \mathrm{area}(\beta) \cdot \Bigl(v.\mathrm{pad}(T, \beta) \cdot \prod_i v.\mathrm{pad}(L_i, \alpha_i)\Bigr).\mathrm{hull}_{v.\mathrm{const}}\!\Bigl(\frac{\Lambda}{\mathrm{area}(\beta)}\Bigr).$$

- **Theorem 3.2 (Sub-exponential hull growth and zero algebraic entropy over `v.field`)**
  `SteinbergForms.Variety.Var.raw_sys_top_pow_le_geometric`, `raw_sys_bot_pow_le_geometric`, and `noEntropy` (`GaussianModel.SteinbergForms.Variety.Entropy:90`, `93`, `123`)

  *Statement:* Assume $[\mathtt{IsRich}\ \Omega]$, let $v : S.\mathrm{Var}$, and let $A : \Omega.\mathrm{Sub}\ \mathrm{Unit}$ belong to `v.field`.
  1. For every $\rho > \mathrm{exc}(\top, A)$, there exists $C$ such that $((\mathrm{sys}\ \top\ A)^m).\mathrm{raw}_{v.\mathrm{const}}(t^2) \le C t \rho^m$ for all $m \in \mathbb{N}$ and $t \ge 0$.
  2. For every $\rho > \mathrm{rk}(A)$, there exists $C$ such that $((\mathrm{sys}\ A\ \bot)^m).\mathrm{raw}_{v.\mathrm{const}}(t^{-2}) \le C \rho^m / t$ for all $m \in \mathbb{N}$ and $t > 0$.
  3. Consequently, `NoEntropy v.const A` holds: for every $q > 1$, both normalized hull ratios of $(\mathrm{sys}\ \top\ A)^m$ at scale $q^m$ (divided by $\mathrm{exc}(\top, A)^m$) and of $(\mathrm{sys}\ A\ \bot)^m$ at scale $q^{-m}$ (divided by $\mathrm{rk}(A)^m$) converge to $0$ as $m \to \infty$.

- **Theorem 3.3 (Rational-field frame extraction and base-change extension of framed function algebras)**
  `SteinbergForms.Functions.Inside.exists_framed` (`GaussianModel.SteinbergForms.Variety.RationalFrames:63`) and `SteinbergForms.Functions.Framed.exists_extends` (`GaussianModel.SteinbergForms.Variety.BaseChange:80`)

  *Statement:*
  1. (`exists_framed`): Under $[\mathtt{IsRich}\ \Omega]\ [S.\mathtt{UniqueFrames}]$, any function algebra $\mathcal{F} : \mathrm{Functions}\ G\ \Phi\ E\ \mathrm{Fn}$ embedded inside a rational field $R : v.\mathrm{RationalField}\ \Phi$ ($I : \mathcal{F}.\mathtt{Inside}\ R$) with `R.HasPoints`, `R.NearFrames`, and frequently dense $G$-orbit in `S.generic` admits a canonical framed variety model $\mathcal{M} : \mathcal{F}.\mathrm{Framed}$ coming from $(v, I.\mathrm{emb})$.
  2. (`exists_extends`): Under `[IsRich Fn] [IsRich E']`, any framed function algebra $\mathcal{M} : \mathcal{F}.\mathrm{Framed}$ and any base-field/group enlargement $L : \mathcal{F}.\mathrm{Larger}\ \Phi'\ E'$ extend to a rich complete tensor world $\mathrm{Fn}'$, enlarged function algebra $\mathcal{F}'$, and framed variety $\mathcal{M}' : \mathcal{F}'.\mathrm{Framed}$ with $\mathtt{Nonempty}(\mathcal{M}.\mathtt{Extends}\ \mathcal{M}'\ L)$.

## 4. The proofs, worked through

### Proof of Theorem 3.1 (Pad sizes, generic function-field $G$-action, and star hull bounds)

*Step-by-step derivation following `FunctionField.lean`, `Stars/Defs.lean`, and `Stars.lean`:*
1. **$G$-action and generic germ approximation on `v.field` (`FunctionField`)** (`GaussianModel.SteinbergForms.Variety.FunctionField:13`-`119`):
   - `exists_act` (`lines 38-44`) extends the trivial $G$-action on `v.const` to `v.field` by sending each generator $T.K(v.\mathrm{pt}, \psi) \mapsto T.K(v.\mathrm{pt}, \psi.\mathrm{about}\ g) = T.K(g \cdot v.\mathrm{pt}, \psi)$ (`T.K_smul`), justified because `v.generic.smul g` preserves the complete metric-ultraproduct type `v.sameType` (`line 43`)!
   - For any $A \in v.\mathrm{field}$ supported on $R \subseteq \mathrm{Site}$, `exists_values` (`lines 94-119`) approximates $A$ at tolerance $2^{-n}$ by relational images $\mathtt{Q.relImage(Frame.block}\ T\ \psi\ v.\mathrm{pt}\mathtt{)}$, passes to a Cauchy limit germ $Y : P \to \Omega.\mathrm{Sub}\ \iota$ via dyadic thresholding `exists_germ` (`lines 13-32`), and uses site-permutation copying `exists_copy` (`line 113`) to project $Y(y)$ back onto `On R (Z y)`.
2. **Pad ranks and star hull lower bound (`Stars.Defs` and `Stars`)** (`Variety.Stars.Defs:17`-`66`; `Variety.Stars:18`-`26`):
   - `size_pad` (`Stars.Defs:17`) and `rank_pad` (`line 19`) evaluate $\mathtt{(sys}\ T.\mathrm{space}\ (T.K\ v.\mathrm{pt}\ \alpha)\mathtt{).size}$ and `.rank` directly from `T.rk_space` and `S.exc_K`; `HasWidth.mul` (`line 58`) concatenates leaf index sets $\iota \oplus \kappa$.
   - `StarAt.le_hull` (`Stars:18`) applies the lower star-covering axiom `S.lists` (via `Leaves.le_hull` in `Stars.Multiplicities`) to show that multiplying $\prod_i v.\mathrm{pad}(L_i, \alpha_i)$ against a thin root pad $v.\mathrm{pad}(T, \beta)$ captures the full volume $\min(\Lambda, G.\mathrm{vol}(w))$ up to the boundary slack $G.\mathrm{slack}(w, S.\mathrm{bound} \cdot \sum_i \mathrm{peak}(\alpha_i))$.

---

### Proof of Theorem 3.2 (Zero algebraic entropy via wide disjoint-site filling frames)

*Conceptual outline:* In continuous-rank geometry, an arbitrary element $A \in v.\mathrm{field}$ is only an $\varepsilon$-limit of relational expressions in jet kernels $T_i.K(v.\mathrm{pt}, \psi_i)$, so taking $m$-th powers $(\mathrm{sys}\ \top\ A)^m$ or $(\mathrm{sys}\ A\ \bot)^m$ could a priori suffer exponential rank inflation $(C \cdot \mathrm{rk}(A))^m$! `Entropy.exists_fills` (`Entropy:26`) prevents this by constructing, for every $\eta > 0$, a **fresh wide frame $W \in v.\mathrm{frames}$ on disjoint sites** (`W.sites` disjoint from $A$ and all $T_i$) together with a tiny thin cell $\alpha \in G.\mathrm{thin}$ such that $A$ is $\eta^2/2$-trapped inside a $W$-section correspondence $\Gamma_W$ controlled by $\mathtt{v.pad}(W, \alpha)$! Because $\mathtt{v.pad}(W, \alpha)$ is a *geometric* linear-system pad on the finite-dimensional ($2m$-dimensional!) group $G$, the $m$-th power $(v.\mathrm{pad}\ W\ \alpha)^m$ has polynomial width growth $O(m)$, so its number of constant relations grows only *polynomially* in $m$ (`few_const_pad`, `line 57`), bounding the exponential base by $(1 + \eta)\,\mathrm{rk}(A) < \rho$!

*Step-by-step derivation following `Entropy.lean`:*
1. **Disjoint-site wide frame filling (`Entropy.exists_fills`)** (`GaussianModel.SteinbergForms.Variety.Entropy:26`-`72`):
   - Approximate $A$ within $\varepsilon / 2$ by $B_0 = R.\mathrm{relImage}(\mathrm{Frame.block}\ T\ \psi\ v.\mathrm{pt})$ (`line 28`), shrink $\psi_i$ slightly to $\psi_i.\mathrm{lower}(\delta)$ (`line 29`), and pick a thin non-zero cell $\alpha \in G.\mathrm{thin}$ satisfying $\mathtt{InGraphs}(\psi_i, \dots)$ (`line 30`).
   - Using `SmallDeficitClass` (`line 34`) and `exists_le_excess_grid` (`line 33`), choose width $w \gg 1$ so $(C \cdot D) / w \le \mathrm{area}(\alpha) \cdot (\varepsilon / 2)$ (`line 39`), and invoke `v.exists_frame_off` (`line 41`) to pick a frame $W \in v.\mathrm{frames}$ of width $(w, w)$ whose site support `W.sites` is completely disjoint from $A$, $R$, and all $T_i$!
   - By `few_const_pad` (`line 57`), powers of $\mathtt{v.pad}(W, \alpha)$ satisfy sub-geometric hull bounds, while `jets_relImage_le` (`lines 16, 65`) and `W.D_le_box` (`line 68`) trap the $W$-jets of $B_0$, proving $\mathtt{Fills}(v.\mathrm{const}, v.\mathrm{field}, W.\mathrm{sites}, W.\mathrm{space}, W.K(v.\mathrm{pt}, \alpha), \dots)$ (`line 53`).
2. **Direct/opposite power bounds and `noEntropy` (`Entropy:74`-`131`):**
   - `raw_sys_top_pow_le_geometric` (`line 90`) applies `direct_le` to `exists_fills`.
   - For the opposite system $\mathtt{sys}(A, \bot)$, `raw_sys_bot_pow_le_geometric` (`lines 93-121`) chooses $\eta > 0$ with $(1 + \eta)(\mathrm{rk}(A) + \eta^2/2 + \eta) < \rho$, traps $(\mathrm{sys}\ A\ \bot)^m$ via `f.traps` (`line 103`), extracts $O((1 + \eta)^m)$ constant relations via `exists_relations` (`line 108`), and applies `rawHull_le_exc_div_add` (`line 113`) to bound the raw hull at $t^{-2}$ by $(2 C + 4) \rho^m / t$.
   - `tendsto_of_rates` (`lines 74-83`) sets $t = (\sqrt{q})^m$ with $1 < \sqrt{q}$ and picks $\rho \in (a, \sqrt{q}\,a)$ so $\rho^m / ((\sqrt{q})^m a^m) = (\rho / (\sqrt{q}\,a))^m \to 0$ as $m \to \infty$, proving `noEntropy` (`line 123`)!

---

### Proof of Theorem 3.3 (Symmetric rational frames and iterated-ultraproduct base change)

*Step-by-step derivation following `RationalFrames.lean` and `BaseChange.lean`:*
1. **Extracting a framed model from an embedded function algebra (`Inside.exists_framed`)** (`GaussianModel.SteinbergForms.Variety.RationalFrames:63`-`95`):
   - From `I.regular p` (`line 65`), `near.exists_orbit` and `o.exists_symmetric` (`lines 66-67`) extract a $\Phi$-orbit of full frames and a $\Phi$-symmetric ground field `(F, s : R.Symmetric F)` generating `I.emb.range`.
   - Restricting $P$ to the $G$-invariant locus $Q = \{x \in P \mid F.\mathrm{adjoin}(x) \le I.\mathrm{emb.range}\}$ (`line 69`) and pulling back along `I.emb` via `F.exists_under` (`line 70`) produces the intrinsic variety $S_0$ on `Fn` and $\Phi$-symmetries $\mathtt{sym}(\varphi)$ (`lines 73-77`), assembling $\mathcal{M} : \mathcal{F}.\mathtt{Framed}$ and $\mathcal{M}.\mathtt{ComesFrom}\ v\ I.\mathrm{emb}$ (`lines 79-94`).
2. **Base-change extension (`Framed.exists_extends`)** (`GaussianModel.SteinbergForms.Variety.BaseChange:17`-`158`):
   - $\mathcal{M}\mathtt{.v.exists\_extend}$ (`line 82`) constructs the amalgamated tensor world $N$ and extended variety $(S, v)$ over $E'$, lifting each $\varphi \in \Phi'$ to a ground symmetry `s : Hom` and sited field automorphism $\rho(\varphi) : N \to N$ via `e.exists_lift` and `v.exists_hom` (`lines 92-104`).
   - To verify `enough` (existence of generic constant-field specialization points of $N$ into an ultraproduct of $E'$, `lines 147-155`), `exists_variety_ultrapower_generic` (`line 17`) realizes `id : P -> P` as a generic point of the ultrapower variety over `Ultrafilter.of S.generic`, `Ext.exists_point` (`line 33`) lifts the specialization to an ultrafilter $\mathcal{V}$ over the $\mathcal{U}$-ultrapower of $E'$, and `FieldUltraproduct.flatten` (`line 151`) flattens the iterated ultraproduct $(\mathcal{V}, \mathcal{U})$ into a single ultraproduct of $E'$!

## 5. What we learn

1. **Continuous biscaled Newton-Okounkov jet cells (`Cell G` with $du \otimes d(a_0^m) \otimes d(a_1^m)$) turn discrete asymptotic Riemann-Roch into exact finite-scale linear identities:**
   In classical birational geometry, dimensions of jet-vanishing subspaces $H^0(X, \mathcal{L}^{\otimes k} \otimes \mathcal{I}_Z(k))$ only match Euclidean volumes of Newton-Okounkov bodies asymptotically up to $O(k^{\dim X - 1})$ boundary errors as $k \to \infty$. By working in a complete continuous-rank tensor world $\Omega$ ($[\mathtt{Tensor}\ \Omega]\ [\mathtt{Complete}\ \Omega]$) and measuring vanishing profiles $(u, a) \in G \times \mathbb{R}_{>0}^2$ with the Stieltjes measure $du \otimes d(a_0^m) \otimes d(a_1^m)$ (`Cell.Defs:29`-`34`), `Variety` (`Defs:108`) enforces **exact** jet-excess equality $\mathrm{exc}(T.\mathrm{space}, T.K(x, \psi)) = T.\mathrm{unit} \cdot \mathrm{area}(\psi)$ at every admissible scale, while retaining all Leibniz product inclusions via cell subtraction $C - A$ and `InGraphs`!
2. **Proving zero algebraic entropy of continuous-rank function fields by disjoint-site wide-frame trapping (`Entropy.exists_fills`):**
   Even though `Variety` has no local coordinate rings, `Entropy.lean` (`lines 26-131`) recovers the fundamental finite-transcendence-degree / polynomial-growth law of algebraic function fields (`NoEntropy v.const A`) in `133` lines: trapping any $A \in v.\mathrm{field}$ inside a fresh wide frame $W$ on disjoint sites reduces the growth of arbitrary relational expressions $(\mathrm{sys}\ \top\ A)^m$ and $(\mathrm{sys}\ A\ \bot)^m$ to the polynomial-width growth of a single geometric pad $(v.\mathrm{pad}\ W\ \alpha)^m$.

## 6. Human sources

- A. Okounkov, *Brunn-Minkowski inequality for multiplicities*, Inventiones Mathematicae 125 (1996), no. 3, pp. 405-411.
- R. Lazarsfeld and M. Mustață, *Convex bodies associated to linear series*, Annales Scientifiques de l'École Normale Supérieure (4) 42 (2009), no. 5, pp. 783-835 (classical Newton-Okounkov bodies and asymptotic volume formulas for linear series and jet vanishing, compared with the continuous-rank biscaled cell volume axioms `DimGroup.vol`, `Cell.area`, and `Variety.exc_K` in `Cell.Defs:27`-`158` and `Variety.Defs:108`).

Source comparison and literature-search notes:
- Beyond the structural analogy with Newton-Okounkov linear-system volume theory (Okounkov 1996; Lazarsfeld-Mustață 2009), the continuous-rank sited-subobject variety formalism (`SteinbergForms.Frame`, `SteinbergForms.Variety`), biscaled Stieltjes jet-cell lattice (`Cell G`), and disjoint-site zero-entropy theorem (`Variety.Var.noEntropy`) are new internal constructions of `GaussianModel` with no found counterpart in the published human literature (`none found`; searched: `"Okounkov" "Lazarsfeld" "Mustata" "Convex bodies associated to linear series" 2009 jet vanishing volume linear systems` and `continuous rank synthetic variety biscaled jet cell Stieltjes measure`).
