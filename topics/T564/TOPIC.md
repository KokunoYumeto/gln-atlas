# T564: `AbcConjecture.SerreUniformity` --- Unconditional Proof of Serre's Open-Image Uniformity Theorem for Non-CM Elliptic Curves Over Number Fields via the Slope-$3$ Witt-Jet $abc$ Bound

*Walkthrough written by `Gemini 4 Carbon at high effort`.*

## 1. What the topic builds and why

`T564` (`AbcConjecture.SerreUniformity`, `2` files, `205` lines, `18` declarations, `0` axioms, `0` `sorry` tokens) derives an unconditional, explicitly effective resolution of **Serre's 1972 Open-Image Uniformity Problem** for elliptic curves without complex multiplication over $\mathbb{Q}$ and over arbitrary number fields $F$ (`SerreUniformityQuestion.statement` at `AbcConjecture.SerreUniformity.Proof.SerreUniformityQuestion:88`).

Specifically, for any number field $F$ of degree $d = [F:\mathbb{Q}]$, any elliptic curve $W / F$ without geometric complex multiplication ($\operatorname{End}_{\overline{F}}(W) \simeq \mathbb{Z}$), and any prime $p > 2^{2^{141}} d^4$ (`Published.SerreUniformityQuestion.largeImageAbove` at `AbcConjecture.SerreUniformity.Proof.SerreUniformityQuestion:48`):
- the mod-$p$ Galois representation $\bar{\rho}_{W, p} : \mathrm{Gal}(\overline{F}/F) \to \mathrm{Aut}(W[p]) \simeq \mathrm{GL}_2(\mathbb{F}_p)$ always contains $\mathrm{SL}_2(\mathbb{F}_p)$; and
- whenever $p \nmid \operatorname{discr}(F)$, $\bar{\rho}_{W, p}$ is **surjective** onto $\mathrm{GL}_2(\mathbb{F}_p)$ (in particular, over $F = \mathbb{Q}$ where $\operatorname{discr}(\mathbb{Q}) = 1$, $\bar{\rho}_{W, p}$ is surjective for every non-CM elliptic curve $W/\mathbb{Q}$ and every prime $p > 2^{2^{142}}$, `Published.SerreUniformityQuestion.serreUniformityRatAbove` at `:82`).

On the global route map (`out/MAP.md` Trunk D / Trunk B bridge and `out/map/MAP_6.md`), `T564` is the culmination of the explicit $abc$ corollary chain in `GaussianModel.AbcAndZeta` (`Abc.absLogHeight₁_le_slope_two` in `T010` / `GaussianModel.AbcAndZeta.Vojta.Abc.SlopeTwo` and `SerreUniformityTheory.hasLargeImage_of_abcBound` in `GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.Uniformity`), and it is **not** merely a standalone terminal corollary: `T564` is imported directly by `Reciprocity.FontaineMazur.EllipticCurves.SatoTate.LargeImage` and `Reciprocity.FontaineMazur.EllipticCurves.SatoTate.Main` (`T239`) to supply residual large-image / irreducibility input for symmetric-power potential automorphy of non-CM elliptic curves over number fields, feeding `Results.riemann_hypothesis_automorphic_and_sato_tate` and `Results.grandRiemann` in `T021` (`Results`).

---

## 2. The definitions

We inspect every definition in `AbcConjecture.SerreUniformity.Statement.SerreUniformityQuestion` (`:19`--`109`) and compare it with the classical arithmetic-geometric notions.

- **`SerreUniformityQuestion.GaloisImages.Points`, `arithmeticAction`, `WithoutComplexMultiplication`, `ContainsSpecialLinear`, and `Full`** (`AbcConjecture.SerreUniformity.Statement.SerreUniformityQuestion:19, 21, 25, 29, 33`):
  - For a Weierstrass curve $W$ over a field $F$, `Points W` (`:19`) is the additive group `(W.baseChange (AlgebraicClosure F)).toAffine.Point` of $\overline{F}$-points of $W$ (when $W.\Delta \ne 0$, the elliptic curve $W(\overline{F})$), equipped with the coordinatewise Galois action `arithmeticAction W` ($\sigma \in \mathrm{Gal}(\overline{F}/F)$, `:21`--`23`).
  - `WithoutComplexMultiplication W` (`:25`--`27`) asserts that for **every** complex embedding $\sigma : F \hookrightarrow \mathbb{C}$ and **every** Weierstrass period pair $L : \mathrm{PeriodPair}$ whose Eisenstein invariants satisfy $L.g_2 = c_4(\sigma(W)) / 12$ and $L.g_3 = c_6(\sigma(W)) / 216$, every complex endomorphism multiplier $\alpha \in \mathbb{C}$ stabilizing the period lattice ($\forall \omega \in L.\mathrm{lattice},\ \alpha \omega \in L.\mathrm{lattice}$) is a rational integer ($\exists n \in \mathbb{Z},\ \alpha = n$).
  - `ContainsSpecialLinear W p` (`:29`--`31`) asserts existence of an injective additive homomorphism $e : (\mathbb{Z}/p\mathbb{Z})^2 \hookrightarrow W(\overline{F})$ whose image is the exact $p$-torsion subgroup $W[p] = \{T \in W(\overline{F}) : p T = 0\}$ such that for every $g \in \mathrm{SL}_2(\mathbb{Z}/p\mathbb{Z})$ there exists $\sigma \in \mathrm{Gal}(\overline{F}/F)$ acting on $e(v)$ as $e(g v)$ for all $v \in (\mathbb{Z}/p\mathbb{Z})^2$.
  - `Full W p` (`:33`--`35`) asserts the same with $g$ ranging over all of $\mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$.
  *Comparison & precision flags:*
  1. **Geometric non-CM via complex uniformization (`WithoutComplexMultiplication`):** **Same** mathematical content as $\operatorname{End}_{\overline{F}}(W) \simeq \mathbb{Z}$. Defining non-CM through all embeddings $\sigma : F \hookrightarrow \mathbb{C}$ and matching Weierstrass lattices $\mathbb{C}/\Lambda \simeq \sigma(W)(\mathbb{C})$ automatically captures **geometric** endomorphisms over $\overline{F}$ (not merely $F$-rational endomorphisms), without needing a formal algebraic-scheme endomorphism ring for `WeierstrassCurve` in Mathlib. Note why geometric non-CM is essential: if $W/F$ has CM over a quadratic extension $F(\sqrt{-D}) \supsetneq F$, then $\bar{\rho}_{W,p}(G_F)$ lies in the normalizer of a Cartan subgroup of index $\frac{1}{2}(p \pm 1)$ and never contains $\mathrm{SL}_2(\mathbb{F}_p)$ for $p > 3$.
  2. **Why `ContainsSpecialLinear` vs. `Full` splits at $p \nmid \operatorname{discr}(F)$:** By the Weil pairing on $W[p]$, $\det \bar{\rho}_{W,p} = \chi_{\mathrm{cyc}, p} : G_F \to \mathbb{F}_p^\times$ is the mod-$p$ cyclotomic character. If $F \cap \mathbb{Q}(\zeta_p) \ne \mathbb{Q}$ (which can only happen when $p \mid \operatorname{discr}(F)$), $\det \bar{\rho}_{W,p}(G_F)$ is a proper subgroup of $\mathbb{F}_p^\times$, so `Full W p` is algebraically impossible while `ContainsSpecialLinear W p` still holds! Conversely, when $p \nmid \operatorname{discr}(F)$, $F$ is unramified at $p$ while $\mathbb{Q}(\zeta_p)/\mathbb{Q}$ is totally ramified at $p$, forcing $F \cap \mathbb{Q}(\zeta_p) = \mathbb{Q}$ and $\chi_{\mathrm{cyc}, p}(G_F) = \mathbb{F}_p^\times$, so $\mathrm{SL}_2(\mathbb{F}_p) \subseteq \operatorname{Im}\bar{\rho}_{W,p}$ automatically upgrades to $\operatorname{Im}\bar{\rho}_{W,p} = \mathrm{GL}_2(\mathbb{F}_p)$.

- **`StrongUniformity`, `SerreUniformity`, `SerreUniformityRatAbove`, `LargeImageAbove`, and `Statement`** (`AbcConjecture.SerreUniformity.Statement.SerreUniformityQuestion:47, 67, 87, 101, 105`):
  - `StrongUniformity` (`:47`--`59`): for every number field $F$, non-singular non-CM Weierstrass curve $W/F$ ($W.\Delta \ne 0$), and prime $p > 2^{2^{2^{360 [F:\mathbb{Q}]^2 + 13}}}$ (depending **only on the degree $[F:\mathbb{Q}]$**, independent of both $W$ and $\operatorname{discr}(F)$!), $\operatorname{Im}\bar{\rho}_{W,p}$ contains every $g \in \mathrm{GL}_2(\mathbb{F}_p)$ satisfying $\det g = 1 \vee p \nmid \operatorname{discr}(F)$.
  - `SerreUniformity` (`:67`--`79`): for every $F$, non-CM elliptic $W/F$, and prime $p \nmid \operatorname{discr}(F)$ exceeding $2^{2^{252500 \cdot 2^{[F:\mathbb{Q}]} + 8}} (2 + \lfloor \log_2 |\operatorname{discr}(F)| \rfloor)^{120}$, $\bar{\rho}_{W,p}$ is surjective onto $\mathrm{GL}_2(\mathbb{F}_p)$.
  - `SerreUniformityRatAbove B` (`:87`--`97`): for every non-CM elliptic curve $W/\mathbb{Q}$ and every prime $p > B$, $\bar{\rho}_{W,p} : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(\mathbb{F}_p)$ is surjective.
  - `LargeImageAbove c` (`:101`--`103`): **polynomial dependence on $[F:\mathbb{Q}]$** --- for every $F$, non-CM elliptic $W/F$, and prime $p > c \cdot [F:\mathbb{Q}]^4$, `ContainsSpecialLinear W p` holds and ($p \nmid \operatorname{discr}(F) \implies \mathrm{Full}\ W\ p$).
  - `Statement` (`:105`--`109`): the four-way conjunction
    $$\mathrm{LargeImageAbove}\bigl(2^{2^{2^{20}}}\bigr) \;\wedge\; \mathrm{StrongUniformity} \;\wedge\; \mathrm{SerreUniformity} \;\wedge\; \mathrm{SerreUniformityRatAbove}\bigl(2^{2^{161}}\bigr).$$
  *Precision flag on explicit thresholds:* Notice that `Statement` (`:105`--`109`) packages conservative outer constants ($c = 2^{2^{2^{20}}}$ and $B = 2^{2^{161}}$, plus a discriminant factor in `SerreUniformity`), whereas the actual proved theorems in `Proof/SerreUniformityQuestion.lean` establish strictly sharper bounds with **zero discriminant dependence in the threshold**: `largeImageAbove` (`:48`) proves `LargeImageAbove (2 ^ 2 ^ 141)` (i.e., $p > 2^{2^{141}} [F:\mathbb{Q}]^4$ for all number fields $F$), and `serreUniformityRatAbove` (`:82`) proves `SerreUniformityRatAbove (2 ^ 2 ^ 142)` (i.e., $p > 2^{2^{142}}$ over $\mathbb{Q}$)!

- **Upstream bridge predicate `SerreUniformityTheory.AbcBound`** (`GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.Uniformity:11`--`13`):
  For $A \in \mathbb{R}$, `AbcBound A` asserts that for every number field $F$ and every $x \in F \setminus \{0, 1\}$,
  $$h(x) \le 3\bigl(\operatorname{rad}_{\log}(x) + \delta_F\bigr) + A\sqrt{[F:\mathbb{Q}]},$$
  where $h(x) = \mathrm{absLogHeight}_1(x)$ is the absolute logarithmic projective height of $(1 : x : 1-x)$, $\operatorname{rad}_{\log}(x) = \mathrm{logRadical}(x)$ is the normalized logarithmic radical of the prime ideals supporting $x(1-x)$ up to pole multiplicities, and $\delta_F = \frac{1}{[F:\mathbb{Q}]} \log |\operatorname{discr}(F)|$ (`logRootDiscr F`) is the logarithmic root discriminant of $F$.

---

## 3. The main theorems

### Theorem 3.1 (Unconditional slope-$3$ $abc$ bound with $\sqrt{[F:\mathbb{Q}]}$ degree error)
- **Lean declaration:** `Published.SerreUniformityQuestion.abcBound` (`AbcConjecture.SerreUniformity.Proof.SerreUniformityQuestion:10`)
- **Statement:** For every natural number $a \ge 133$, `SerreUniformityTheory.AbcBound` holds with constant $A = 2^{2^a}$; in particular ($a = 133$), for every number field $F$ and every $x \in F \setminus \{0, 1\}$,
  $$h(x) \le 3\bigl(\operatorname{rad}_{\log}(x) + \log |\operatorname{discr}(F)|^{1/[F:\mathbb{Q}]}\bigr) + 2^{2^{133}}\sqrt{[F:\mathbb{Q}]}.$$

### Theorem 3.2 (Uniform large Galois image above $2^{2^{141}} [F:\mathbb{Q}]^4$ and resolution of Serre's Uniformity Question)
- **Lean declarations:**
  - `Published.SerreUniformityQuestion.hasLargeImage` (`AbcConjecture.SerreUniformity.Proof.SerreUniformityQuestion:35`)
  - `Published.SerreUniformityQuestion.largeImageAbove` (`AbcConjecture.SerreUniformity.Proof.SerreUniformityQuestion:48`)
  - `Published.SerreUniformityQuestion.hasLargeImage_of_four_mul_finrank_lt` (`AbcConjecture.SerreUniformity.Proof.SerreUniformityQuestion:54`)
  - `Published.SerreUniformityQuestion.strongUniformity`, `serreUniformity`, `serreUniformityRatAbove`, and `SerreUniformityQuestion.statement` (`AbcConjecture.SerreUniformity.Proof.SerreUniformityQuestion:66, 72, 82, 88`)
- **Statement:**
  1. (`largeImageAbove`) For every $b \ge 141$, every number field $F$, every elliptic curve $W/F$ satisfying `WithoutComplexMultiplication W`, and every prime $p > 2^{2^b} [F:\mathbb{Q}]^4$:
     $$\mathrm{SL}_2(\mathbb{F}_p) \subseteq \operatorname{Im}\bar{\rho}_{W,p}, \qquad \text{and} \qquad p \nmid \operatorname{discr}(F) \implies \operatorname{Im}\bar{\rho}_{W,p} = \mathrm{GL}_2(\mathbb{F}_p).$$
  2. (`serreUniformityRatAbove`) For every $b > 141$ (in particular $b = 142$, threshold $B = 2^{2^{142}}$), every non-CM elliptic curve $W/\mathbb{Q}$, and every prime $p > 2^{2^b}$, the mod-$p$ Galois representation $\bar{\rho}_{W,p} : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(\mathbb{F}_p)$ is surjective.
  3. (`SerreUniformityQuestion.statement`) `SerreUniformityQuestion.Statement` holds unconditionally.

---

## 4. The proofs, worked through

### 4.1 Upstream arithmetic mechanism: why a **slope-$3$** $abc$ inequality solves Serre's Uniformity Problem

*Conceptual idea:* Before stepping through the 92 lines of `Proof/SerreUniformityQuestion.lean`, it is essential to see *why* a fixed-slope $abc$ bound with coefficient **$3$** (rather than $1 + \varepsilon$) suffices to rule out all small mod-$p$ Galois images (including the stubborn non-split Cartan normalizer!) for $p > 2^{2^{141}}[F:\mathbb{Q}]^4$.

We inspect the upstream proof in `GaussianModel.AbcAndZeta.Vojta.Abc.SlopeTwo` (`:173`--`197`) and `GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.Uniformity` (`:15`--`223`):
1. **Length-$2$ Witt-jet slope-$(2 + \frac{1}{t+1})$ $abc$ bound (`Abc.absLogHeight₁_le_slope_two`, `GaussianModel.AbcAndZeta.Vojta.Abc.SlopeTwo:173`):**
   Using auxiliary polynomials on length-$2$ Witt-vector jet spaces (`JetRing K (fun _ => 2)`, where the second Witt coordinate carries $p$-weight $p$, `:19`--`25`), `SlopeTwo` proves for every $t \in \mathbb{N}$, $e \ge 11$, number field $F$, and $x \in F \setminus \{0, 1\}$:
   $$h(x) \le \left(2 + \frac{1}{t + 1}\right)\bigl(\operatorname{rad}_{\log}(x) + \delta_F\bigr) + 2^{(4096(t+1))^e}\bigl(1 + \log[F:\mathbb{Q}]\bigr)^{2^{60}}.$$
   Specializing to $t = 0, e = 11$ yields slope $2 + 1 = 3$ with additive constant $2^{4096^{11}}(1 + \log d)^{2^{60}} = 2^{2^{132}}(1 + \log d)^{2^{60}}$.
2. **Legendre $\lambda$-field height amplification vs. $p$-compressed bad-reduction radical (`Uniformity.lean:15`--`223`):**
   Suppose $\bar{\rho}_{W,p}(G_F)$ fails `HasLargeImage W p` for a large prime $p$ (`Uniformity.lean:214`--`222`). Then `exists_smallImagePoint` (`GaussianModel.AbcAndZeta.Corollaries.SerreUniformity.Reduction`, `:220`) extracts a point $S : \mathrm{SmallImagePoint}\ p$ after adjoining $2$-torsion to pass to the Legendre $\lambda$-field $K = S.\mathrm{lambdaField}$ of degree $[K:\mathbb{Q}] \le 16 [F:\mathbb{Q}]$, where
   $$j(W) = \mathrm{legendreJ}(\lambda) = 256\,\frac{(\lambda^2 - \lambda + 1)^3}{\lambda^2 (1 - \lambda)^2}, \qquad \lambda \in K \setminus \{0, 1\}.$$
   - On one hand, `absLogHeight₁_legendreJ_le` (`Uniformity.lean:25`--`30`) gives $h(j(W)) \le 13\,h(\lambda) + 300$, and applying `AbcBound A` to $\lambda \in K \setminus \{0, 1\}$ (`SmallImagePoint.absLogHeight₁_le` at `:32`--`37`) yields
     $$h(j(W)) \le 13\Bigl(3\bigl(\log S.\mathrm{badModulus} + \delta_K\bigr) + A\sqrt{[K:\mathbb{Q}]}\Bigr) + 300,$$
     using `SmallImagePoint.logRadical_le` (`:15`--`23`, which bounds $\operatorname{rad}_{\log}(\lambda) \le \log S.\mathrm{badModulus}$ because at every finite place outside $6 \cdot S.\mathrm{badModulus}$ where $j(W)$ is $v$-integral, $\lambda$ and $1 - \lambda$ are $v$-units!).
   - On the other hand, why are $b = \log S.\mathrm{badModulus}$ and $\delta = \delta_K$ *much smaller* than the reference height $H = S.\mathrm{referenceHeight}$ (roughly $\max(h(j(W)), \dots)$)? Because when $\operatorname{Im}\bar{\rho}_{W,p}$ is trapped inside a proper maximal subgroup of $\mathrm{GL}_2(\mathbb{F}_p)$ (Borel, exceptional, or split/non-split Cartan normalizer!), either:
     - $W$ has potentially multiplicative reduction at a prime $\mathfrak{q}$ where the $p$-torsion subgroup forces the valuation $v_{\mathfrak{q}}(\Delta_{\min})$ of the minimal discriminant (and hence the cusp multiplicity of $\lambda(1 - \lambda)$) to be **divisible by $p$** (`S.log_badModulus_le` at `:125`, dividing the height contribution to $\log S.\mathrm{badModulus}$ by $p / ((1 + \log p)[K:\mathbb{Q}])$!), or
     - $W$ has good/potentially good reduction controlled by small-degree auxiliary isogenies / Frobenius traces (`S.smallIsogenyCount`, bounded via divisor counts in `smallIsogenyCount_mul_le` at `:47`--`72`, while Faltings/Masser--Wustholz-free height-vs-isogeny comparison `S.sq_le_referenceHeight` at `:115` forces $H \ge 100 k$ at the scale $k = \lfloor p^{1/8} \rfloor$!).
   - Quantitatively (`IsScale` at `Uniformity.lean:74`--`169`), choosing $x = p^{1/256} \ge A \ge e^{2^{104}}$ and $k = \lfloor x^{32} \rfloor = \lfloor p^{1/8} \rfloor$ (`exists_isScale` at `:173`--`210` under $p \ge A^{256} d^4$):
     - `le_referenceHeight_div` (`:108`) gives $k \le H / 100$;
     - `mul_log_badModulus_le` (`:122`) gives $b = \log S.\mathrm{badModulus} \le H / 1000$;
     - `logRootDiscr_le_referenceHeight` (`:134`) gives $\delta = \delta_K \le H / 100$;
     - and $A\sqrt{[K:\mathbb{Q}]} \le k$ (`exists_isScale` at `:175`).
     Plugging these four bounds into $H \le 13(3(b + \delta) + k) + 2k + b$ (`lt_mul_of_abcBound` at `:156`--`168`) gives
     $$H \le 39\left(\frac{H}{1000} + \frac{H}{100}\right) + 15\frac{H}{100} + \frac{H}{1000} = 0.58 H < H,$$
     a contradiction (`lt_irrefl H`)! Notice how generous the margin is: any fixed $abc$ slope $< \frac{85}{26} \approx 3.269$ works, so slope $3$ wins cleanly without needing $1 + \varepsilon$!

### 4.2 Step-by-step derivation in `AbcConjecture.SerreUniformity.Proof.SerreUniformityQuestion`

1. **Absorbing $(1 + \log d)^{2^{60}}$ into $2^{2^a} \sqrt{d}$ (`abcBound`, `:10`--`31`):**
   Write $a = e + 1$ with $e \ge 132$, $s = 60$, $d = [F:\mathbb{Q}] \ge 1$, and $E = 2^{2^e} \ge 2^{2^{132}}$.
   - Applying the elementary calculus bound $(1 + \log d)^N \le (1 + \varepsilon^{-1})^N d^{\varepsilon N}$ (`one_add_log_pow_le_rpow` at `:21`--`22`) with $N = 2^{60}$ and $\varepsilon = (2 \cdot 2^{60})^{-1}$ (so $\varepsilon N = 1/2$, giving $d^{1/2} = \sqrt{d}$) yields
     $$(1 + \log d)^{2^{60}} \le (1 + 2 \cdot 2^{60})^{2^{60}}\sqrt{d} \le (2^{62})^{2^{60}}\sqrt{d} = 2^{62 \cdot 2^{60}}\sqrt{d} \le E\sqrt{d},$$
     since $62 \cdot 2^{60} < 2^{66} \le 2^{132} \le 2^e$ (`log_le` at `:18`--`26`).
   - Substituting `Abc.absLogHeight₁_le_slope_two` ($t = 0$, giving $2^{(4096 \cdot 1)^{11}} = 2^{2^{132}} \le E$) into `:27`--`31` gives
     $$h(x) \le 3(\operatorname{rad}_{\log}(x) + \delta_F) + E \cdot (1 + \log d)^{2^{60}} \le 3(\operatorname{rad}_{\log}(x) + \delta_F) + E^2\sqrt{d} = 3(\operatorname{rad}_{\log}(x) + \delta_F) + 2^{2^{e+1}}\sqrt{d}.$$
2. **Matching the scale condition $A^{256} d^4 \le p$ (`hasLargeImage` and `largeImageAbove`, `:35`--`52`):**
   - Given $b \ge 141$, write $b = a + 8$ so $a \ge 133$ (`:38`).
   - First (`large` at `:39`--`42`), since $a \ge 133 \ge 105$ and $\log 2 > 0.693 > 2^{-1}$, $\log(2^{2^a}) = 2^a \log 2 \ge 2^{105} \log 2 > 2^{104}$, so $e^{2^{104}} \le 2^{2^a} = A$.
   - Second (`le_p` at `:43`--`45`), $A^{256} = (2^{2^a})^{2^8} = 2^{2^a \cdot 2^8} = 2^{2^{a+8}} = 2^{2^b}$, so the hypothesis $2^{2^b} d^4 < p$ implies $A^{256} d^4 \le p$.
   - Invoking `hasLargeImage_of_abcBound hW (abcBound _) large le_p` (`:46`) yields `HasLargeImage W p`, which `largeImageAbove` (`:48`--`52`) splits into `ContainsSpecialLinear W p` (for $s \in \mathrm{SL}_2(\mathbb{F}_p)$, `.inl s.2`) and $p \nmid \operatorname{discr}(F) \implies \mathrm{Full}(W, p)$ (`.inr unramified`).
3. **Absorbing $d^4$ into an increment $b \mapsto b + 1$ of the double exponential (`hasLargeImage_of_four_mul_finrank_lt`, `:54`--`64`):**
   - If $c = b + 1 > 141$ (so $b \ge 141$) and $4 d < c = b + 1$, then $d < 2^d \implies d^4 \le 2^{4 d}$, whence
     $$2^{2^b} d^4 \le 2^{2^b + 4 d} \le 2^{2^b + b} \le 2^{2^{b+1}} = 2^{2^c} < p$$
     since $b < 2^b$ (`:59`--`64`).
4. **Deducing `strongUniformity`, `serreUniformity`, `serreUniformityRatAbove`, and `statement` (`:66`--`90`):**
   - `strongUniformity` (`:66`--`70`): sets $c = 2^{360 d^2 + 13}$; since $d \ge 1$, both $141 < c$ and $4 d < 360 d^2 + 13 < 2^{360 d^2 + 13} = c$ hold by `lt_two_pow_self` and `nlinarith`.
   - `serreUniformity` (`:72`--`80`): drops the $(2 + \lfloor \log_2 |\operatorname{discr}(F)| \rfloor)^{120} \ge 1$ factor via `Nat.le_mul_of_pos_right` (`:76`--`77`), applies `hasLargeImage_of_four_mul_finrank_lt` with $c = 252500 \cdot 2^d + 8 > \max(141, 4 d)$, and passes `unramified` ($p \nmid \operatorname{discr}(F)$) to `.inr`.
   - `serreUniformityRatAbove` (`:82`--`86`): over $F = \mathbb{Q}$, $[ \mathbb{Q} : \mathbb{Q} ] = 1$ (`finrank_self`) so $4 \cdot 1 = 4 < 142 \le b$, and $\operatorname{discr}(\mathbb{Q}) = 1$ (`discr_rat` at `:86`) is never divisible by any prime $p$ (`hp.not_dvd_one`), yielding full surjectivity onto $\mathrm{GL}_2(\mathbb{F}_p)$ for every prime $p > 2^{2^b}$ ($b \ge 142$).
   - `SerreUniformityQuestion.statement` (`:88`--`90`) assembles the four conjuncts with $b = 2^{20} \ge 141$ (`2 ^ 2 ^ 2 ^ 20`) and $b = 161 > 141$ (`2 ^ 2 ^ 161`) by `norm_num`.

---

## 5. What we learn

1. **A fixed slope-$3$ $abc$ bound suffices for Serre's Uniformity Conjecture across all number fields:** Folklore discussions of "$abc \implies$ Serre uniformity" over $\mathbb{Q}$ typically invoke $(1 + \varepsilon)$-slope $abc$ inequalities. The formalization in `Uniformity.lean` + `T564` reveals that passing to the degree-$\le 16$ Legendre $\lambda$-field ($j = 256(\lambda^2 - \lambda + 1)^3 / (\lambda^2(1-\lambda)^2)$) compresses both the bad-reduction radical $\log S.\mathrm{badModulus} \le H / 1000$ and the relative root discriminant $\delta_K \le H / 100$ by factors of $100$--$1000$ once $p > A^{256}[F:\mathbb{Q}]^4$, so any fixed $abc$ slope $< 85/26 \approx 3.269$ (in particular the length-$2$ Witt-jet slope-$3$ bound `Abc.absLogHeight₁_le_slope_two` at $t = 0$) already wins!
2. **Polynomial degree dependence $p > 2^{2^{141}} [F:\mathbb{Q}]^4$ and zero discriminant dependence:** Even though `SerreUniformity` (`:67`) includes a $(\log |\operatorname{discr}(F)|)^{120}$ factor in its threshold statement for historical compatibility, `largeImageAbove` (`:48`) proves that the threshold for $\mathrm{SL}_2(\mathbb{F}_p) \subseteq \operatorname{Im}\bar{\rho}_{W,p}$ depends **polynomially on $[F:\mathbb{Q}]$ alone** ($2^{2^{141}} [F:\mathbb{Q}]^4$) and is **completely independent of $\operatorname{discr}(F)$** (the discriminant $\operatorname{discr}(F)$ enters *only* in whether the cyclotomic determinant character $\chi_{\mathrm{cyc}, p} : G_F \to \mathbb{F}_p^\times$ is surjective, i.e., $p \nmid \operatorname{discr}(F)$).

---

## 6. Human sources

- Jean-Pierre Serre, *Proprietes galoisiennes des points d'ordre fini des courbes elliptiques*, Inventiones mathematicae **15** (1972), no. 4, 259--331 (Theoreme 2 proving openness of the adelic torsion Galois image for individual non-CM elliptic curves over number fields, and Section 4.3 posing the uniformity question).
- Barry Mazur, *Rational isogenies of prime degree*, Inventiones mathematicae **44** (1978), no. 2, 129--162 (Theorem 1, ruling out Borel subgroups over $\mathbb{Q}$ for primes $p > 37$).
- Loic Merel, *Bornes pour la torsion des courbes elliptiques sur les corps de nombres*, Inventiones mathematicae **124** (1996), no. 1--3, 437--449 (uniform torsion bounds for elliptic curves over number fields depending only on $[F:\mathbb{Q}]$).
- Yuri Bilu and Pierre Parent, *Serre's uniformity problem in the split Cartan case*, Annals of Mathematics (2) **173** (2011), no. 1, 569--584; and Yuri Bilu, Pierre Parent, and Marusia Rebolledo, *Rational points on $X_0^+(p^r)$*, Annales de l'Institut Fourier (Grenoble) **63** (2013), no. 3, 957--984 (resolving the split Cartan normalizer case over $\mathbb{Q}$).
- Unconditional resolution of Serre's uniformity conjecture including the non-split Cartan normalizer over $\mathbb{Q}$ ($p > 2^{2^{142}}$) and over arbitrary number fields $F$ ($p > 2^{2^{141}}[F:\mathbb{Q}]^4$) via the unconditional length-$2$ Witt-jet slope-$3$ $abc$ bound (`Published.SerreUniformityQuestion.abcBound`, `largeImageAbove`, `serreUniformityRatAbove`, `SerreUniformityQuestion.statement`): **none found** in prior human literature (searched: `"Serre's uniformity" unconditional proof non-CM elliptic curves number fields`; `"Serre uniformity" "non-split Cartan" unconditional proof`; `slope 3 abc bound Legendre lambda Serre uniformity`).

---
