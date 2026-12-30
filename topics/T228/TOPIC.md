# T228: `Reciprocity.RegularWeight.NumberFields`

*Written by `Gemini 4 Carbon at high effort` (`w01`, Phase 2 proof walkthrough).*

## 1. What the topic builds and why

`Reciprocity.RegularWeight.NumberFields` (`26` files, `13,136` lines, `913` declarations) provides the CM-field, biquadratic unramifiedness, cyclic Grunwald--Wang / Kummer tower, conjugate-place separation, and patched weight-kernel operator infrastructure required throughout `Reciprocity.RegularWeight` to move regular-weight Galois representations and unitary/general-linear automorphic forms onto benign CM base fields without colliding with prescribed Galois avoidance extensions.

Within `out/MAP.md` (`MAP_5.md`, `Reciprocity` group), `T228` imports `T007` (`Functoriality.SmallRank.GaloisRepresentations`, `53` edges), `T207` (`SmallRank.NumberFields`, `20`), `T015` (`RegularWeight.GaloisRepresentations`, `19`), `T001` (`16`), and `T029` (`11`), and is imported by `T015` (`GaloisRepresentations`, `40` edges), `T029` (`AutomorphicForms`, `18`), `T225` (`Assembly`, `12`), `T043` (`HeckeAlgebras`, `11`), `T066` (`HomologicalAlgebra`, `7`), and `T033` (`Families`, `7`). All `26` modules lie in the import closure of `20+` of the `29` `Results.*` theorems (`749` declarations reached uniformly across the main reciprocity, functoriality, and $L$-function `Results`).

---

## 2. The definitions

- **Unramified CM Base-Field Class `PolarisedDeformation.Fd` and Boundary Codimension `Codim`** (`Reciprocity.RegularWeight.NumberFields.CMFields.BiquadraticExtension:31`, `Reciprocity.RegularWeight.NumberFields.CMFields.UnramifiedCMField:156`):
  - `PolarisedDeformation.Fd K` characterizes admissible polarized-deformation CM base fields $K$: $K$ is an unramified CM field ($K / K^+$ unramified at all finite primes), contains an imaginary quadratic subfield $\mathbb{Q}(\sqrt{-q_1})$ with $q_1 \equiv 7 \pmod 8$, and contains a real quadratic root $\sqrt{q_1 q_2} \notin \mathbb{Q}$ (`fd_iff`, `BiquadraticExtension:54-60`).
  - `Codim F` (`UnramifiedCMField:156`) asserts that the Baily--Borel boundary codimension condition holds for unitary Shimura varieties over $F$ (satisfied whenever $F$ has strictly more than one archimedean place, i.e., $[F^+ : \mathbb{Q}] > 1$).

- **Conjugate-Place Equivalence `pairSetoid` and Split-Prime Representatives `MiddleDegreeVanishing.Reps`** (`Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces:110`, `Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces:136`):
  For a CM field $E$ and rational prime $\ell$, `pairSetoid ell` identifies places $u, v \mid \ell$ of $E$ when $u = v$ or $u = \bar{v}$ (`UnitaryLift.cP v`), and `Reps ell w` selects one representative from each conjugate pair $\{w, \bar{w}\}$ above $\ell$ with $\bar{w} \neq w$.

- **Patched Weight-Twisted Hecke Operators `opA`, `opK`, and `IsKernelOfWeight`** (`Reciprocity.RegularWeight.NumberFields.Places.CongruenceUnits:623`, `Reciprocity.RegularWeight.NumberFields.Places.CongruenceUnits:749`, `Reciprocity.RegularWeight.NumberFields.Places.CongruenceUnits:754`):
  - `opA a iota' P` (`line 623`) evaluates a multivariable polynomial $P \in S[X_\sigma]$ in the group algebra $S[\mathcal{G}]$ via an Iwahori Hecke action `a.op` on monomials.
  - Given a unitary Hecke frame $F$ and classical weight datum $D$, `opK D i B r` (`line 749`) descends the matrix-weighted prime-to-$v_0$ action $\sum_b B_{a,b} \cdot D.M'.\mathrm{act}(r)(x_b)$ over $S_\infty = \mathcal{O}_E[[X_1, X_2]]$ (`PS E 2`) to the $i$-th patched quotient `(D.V.q i).X`, and `IsKernelOfWeight D i w Z` (`line 754`) certifies that a finitely supported operator kernel $Z$ represents $w \in \overline{\mathbb{Q}}_\ell[F.\mathrm{Lc}.G(2r)]$ twisted at $v_0$ by `D.LocalWeightRep`.
  *Comparison with classical notion:* Formalizes Taylor's locally algebraic patching kernel decomposition separating prime-to-$v_0$ spherical/tame Hecke operators from the $v_0$-algebraic weight representation over $S_\infty$.

---

## 3. The main theorems

1. **Biquadratic Unramified CM Lifting with Galois Avoidance (`BiquadraticExtensionCM.up_main` and `DeRhamReciprocity.fdUp_holds`)** (`Reciprocity.RegularWeight.NumberFields.CMFields.BiquadraticExtension:84`, `Reciprocity.RegularWeight.NumberFields.CMFields.BiquadraticExtension:135`):
   For every CM field $F$ and finite-dimensional extension $Y/\mathbb{Q}$, there exists a CM field $K = F(\sqrt{-q_1}, \sqrt{-q_2})$ satisfying `PolarisedDeformation.Fd K`, `GalOver F K`, and `LinearlyDisjointFromGalois F K Y` (proving `FdUp`), alongside almost-everywhere unramifiedness of induced representations `inducedUnramifiedAlmostEverywhere_holds` (`BiquadraticExtension:165`).

2. **Every Unramified CM Field Has Degree $\ge 4$ and Satisfies `Codim` (`UnramifiedCMNotQuadratic.absurd_quad` and `UnitaryCusps.codim_of_unr`)** (`Reciprocity.RegularWeight.NumberFields.CMFields.UnramifiedCMField:109`, `Reciprocity.RegularWeight.NumberFields.CMFields.UnramifiedCMField:156`):
   No CM field $F$ with `UnitaryLift.Unr F` can have $[F : \mathbb{Q}] = 2$ (`absurd_quad`), hence every unramified CM field has $> 1$ complex place and satisfies `Codim F`.

3. **Distinctness of Complex-Conjugate Split Places and `GoodOf` (`AutomorphicCohomology.splitC_ne` and `WeightedShifting.goodOf_holds`)** (`Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces:132`, `Reciprocity.RegularWeight.NumberFields.Places.SplitEmbeddings:315`):
   - (`splitC_ne`): If a prime $\ell$ splits completely in a CM field $E$, every place $w \mid \ell$ satisfies $\bar{w} \neq w$, yielding finite conjugate-pair representatives `reps_ex` (`ConjugatePlaces:136`).
   - (`goodOf_holds`): From `AdmissibleFieldData`, deduces large-CM-field bounds, $\bar{w} \neq w$ at split places, existence of a third place $w_1 \mid p$ distinct from $w$ and $\bar{w}$ (`OtherPlaceOver.oth`, `SplitEmbeddings:231`), and distinct embeddings $\tau \neq \tau' : L \hookrightarrow \mathbb{C}$ inducing $w$ whenever local degree $\ge 2m \ge 2$ (`OtherPlaceOver.two`, `SplitEmbeddings:267`).

4. **Cyclic Kummer Inert Towers, Prescribed Residue Bounds, and Iwahori Weight Change (`auxiliaryTowerImplication_holds`, `towi_holds`, and `iwahoriWeightChange_holds`)** (`Reciprocity.RegularWeight.NumberFields.CyclicTowers.ResidueBoundSplitField:124`, `Reciprocity.RegularWeight.NumberFields.CyclicTowers.ResidueBoundSplitField:384`, `Reciprocity.RegularWeight.NumberFields.CyclicTowers.GrunwaldWangStep:1021`):
   - (`exists_field_split_completely_over`, `auxiliaryTowerImplication_holds`, `ResidueBoundSplitField:38, 124`): Constructs solvable CM towers $K \subseteq K'$ linearly disjoint from an avoidance field $X$ satisfying `IsDefiniteUnitaryBaseField l N K'` and trivializing prescribed local decomposition groups `loc K P <= Gal K'`.
   - (`cycLoc_holds`, `powLem_holds`, `towi_holds`, `ResidueBoundSplitField:248, 302, 384`): Iterates prime-degree $\ell$-Kummer inert steps while preserving Galois disjointness, multiplying residue cardinalities $q \mapsto q^{\ell^a}$, and lifting $p$-power divisibility $p^{m+a} \mid q^{p^a} - 1$ to embed local Galois groups into $\operatorname{Gal}(\mathbb{Q}(\zeta_{p^N}))$, culminating in `iwahoriWeightChange_holds : DeRhamReciprocity.W2I` (`GrunwaldWangStep:1021`).

---

## 4. The proofs, worked through

### Proof 1: Why No Imaginary Quadratic Field Is Unramified Over $\mathbb{Q}$, and How Biquadratic Extensions Fix It (`UnramifiedCMField`, `BiquadraticExtension`)

*Conceptual idea.* Over $\mathbb{Q}$, Minkowski's discriminant bound prevents any quadratic extension from being unramified everywhere; `UnramifiedCMField` proves the exact CM case directly by elementary $\mathbb{Z}$-lattice arithmetic! Conversely, adjoining *two* distinct primes $q_1, q_2 \equiv 3 \pmod 4$ ($q_1 \equiv 7 \pmod 8$) creates $K_0 = \mathbb{Q}(\sqrt{-q_1}, \sqrt{-q_2})$, which *is* unramified at all finite primes over its real quadratic subfield $K_0^+ = \mathbb{Q}(\sqrt{q_1 q_2})$ (even at $2$, since $-q_1 \equiv -q_2 \equiv 1 \pmod 4$!), and choosing $q_1, q_2$ outside the ramification integer $T$ of $F \cdot Y$ guarantees linear disjointness from $Y$ over $F$ via inertia generators!

*Step-by-step derivation:*
1. **Impossibility of $[F:\mathbb{Q}] = 2$ for unramified CM fields (`UnramifiedCMField:26-159`):** Suppose `Unr F` holds and $F$ has $\le 1$ infinite place, so $[F:\mathbb{Q}] = 2$ (`finrank_eq_two`, `line 26`) and $\mathcal{O}_F^c = \mathbb{Z}$ (`fixed_int`, `line 36`). Since $\operatorname{rank}_{\mathbb{Z}} \mathcal{O}_F = 2$ and $1 \in \ker(c - \mathrm{id})$, $\operatorname{im}(c - \mathrm{id})$ has $\mathbb{Z}$-rank $\le 1$, so some $\theta \in \mathcal{O}_F$ generates all differences $\bar{b} - b = m(\bar{\theta} - \theta)$ (`exists_gen`, `lines 66-83`). Set $\delta := \bar{\theta} - \theta$ ($\bar{\delta} = -\delta$). If $\delta \notin \mathcal{O}_F^\times$, pick a maximal ideal $\mathfrak{m} \ni \delta$; then $\bar{b} - b \in \mathfrak{m}$ for all $b \in \mathcal{O}_F$, contradicting `not_all_mem` (`lines 85-103`: if $\bar{\mathfrak{m}} = \mathfrak{m}$, `Unr F` gives $v_{\mathfrak{m}}(\bar{b}-b) = 1$, impossible; if $\bar{\mathfrak{m}} \neq \mathfrak{m}$, picking $b \in \bar{\mathfrak{m}} \setminus \mathfrak{m}$ gives $\bar{b} \in \mathfrak{m}$ and $b = \bar{b} - (\bar{b}-b) \in \mathfrak{m}$, contradiction!). Thus $\delta \in \mathcal{O}_F^\times$ with inverse $e$ satisfying $\bar{e} = -e$ (`lines 113-127`). Writing $t = \theta + \bar{\theta} \in \mathbb{Z}$, $n = \theta \bar{\theta} \in \mathbb{Z}$, and $m = e^2 \in \mathbb{Z}$, we get $\delta^2 = t^2 - 4n$ and $m(t^2 - 4n) = (\delta e)^2 = 1$ in $\mathbb{Z}$ (`lines 128-140`). Neither $t^2 - 4n = 1$ (which forces $\delta = \pm 1 \implies -\delta = \bar{\delta} = \delta \implies 2 = 0$, `lines 142-151`) nor $t^2 - 4n = -1$ (impossible mod $4$, `sq_sub_ne`, `line 105`) can hold!
2. **Biquadratic unramified CM lift disjoint from $Y$ (`BiquadraticExtension:31-127`):** Given $F$ and $Y$, let $T > 0$ be divisible by all rational primes ramified in $F \cdot Y$ (`exists_A`, `line 87`). Pick two distinct primes $q_1 \neq q_2$ with $q_i = 4 t_i - 1 \equiv 3 \pmod 4$, $q_1 \equiv 7 \pmod 8$, and $q_i \nmid T$ (`ex_q`, `lines 88-90`), and roots $X_i^2 - X_i + t_i = 0$ (so $(2 X_i - 1)^2 = -q_i$). In `fd_k` (`lines 31-61`), any finite-prime inertia element $g \in I_P$ of $k = F(X_1, X_2)$ over $k^+$ cannot lie in $q_1$ and $q_2$ simultaneously: if $q_1 \notin P$, $g$ fixes $X_1$ (`inertia_smul_root_eq`, since $q_1$ and $2$ are invertible mod $P$ because $\operatorname{disc}(X_1^2 - X_1 + t_1) = -q_1$ is odd!), forcing $g \in \operatorname{Gal}(\overline{\mathbb{Q}}/k)$ (`moves`, `lines 49-53`), so $k$ is an unramified CM field satisfying `Fd k`! To prove `LinearlyDisjointFromGalois F k Y` (`lines 94-126`), pick inertia elements $g_1 \in I_{P_1}$, $g_2 \in I_{P_2}$ at primes above $q_1, q_2$ moving $X_1$ and $X_2$ respectively; since $q_1, q_2 \nmid T$, $g_1, g_2 \in \operatorname{Gal}(\overline{\mathbb{Q}} / F \cdot Y)$ while $g_1$ fixes $X_2$ and $g_2$ fixes $X_1$ (`lines 98-105`), so $\{1, g_1, g_2, g_1 g_2\}$ realizes all four sign patterns on $(X_1, X_2)$ inside $\operatorname{Gal}(\overline{\mathbb{Q}} / F \cdot Y)$, splitting every $g \in \operatorname{Gal}(\overline{\mathbb{Q}}/F)$ as $h \cdot s$ with $h \in \operatorname{Gal}(\overline{\mathbb{Q}}/k)$ and $s \in \{1, g_1, g_2, g_1 g_2\} \subset \operatorname{Gal}(\overline{\mathbb{Q}}/Y)$ (`lines 114-126`).

---

### Proof 2: Split-Prime Conjugation Freedom and Grunwald--Wang / Kummer Iwahori Weight Change (`ConjugatePlaces`, `SplitEmbeddings`, `ResidueBoundSplitField`, `GrunwaldWangStep`)

*Step-by-step derivation:*
1. **$\bar{w} \neq w$ above completely split primes (`ConjugatePlaces:80-135`):** If $\ell$ splits completely in $E$, then $|\mathcal{O}_E / \mathfrak{p}_w| = \ell$ and $v_w(\ell) = 1$, so $\mathbb{Z}$ surjects onto $\mathcal{O}_E / \mathfrak{p}_w^k$ for every $k \ge 1$. If $\bar{w} = w$, complex conjugation $c$ stabilizes $\mathfrak{p}_w^k$ and fixes $\mathbb{Z}$, hence $x - c(x) \in \bigcap_{k \ge 1} \mathfrak{p}_w^k = (0)$ (`iInf_pow_eq_bot_of_isDomain`, `lines 85-87`), forcing $c = \mathrm{id}_E$, contradicting `complexConj_ne_one` (`conj_ne`, `lines 88-98`)!
2. **Third place above $p$ (`OtherPlaceOver.oth`, `SplitEmbeddings:231-265`):** Given a real quadratic subfield $k_0 \subseteq L^+$ ($[k_0 : \mathbb{Q}] = 2$) where all $p$-decomposition groups satisfy $\operatorname{Dec}(P) \le \operatorname{Gal}(\overline{\mathbb{Q}}/k_0)$ (i.e., $p$ splits in $k_0$), pick $g \notin \operatorname{Gal}(\overline{\mathbb{Q}}/k_0)$ (`exists_move`, `line 206`). Because complex conjugation $c$ fixes $k_0 \subseteq L^+$ (`hcG`, `line 244`), neither $g$ nor $g c^{-1}$ lies in $\operatorname{Gal}(\overline{\mathbb{Q}}/k_0)$, so $g \cdot P$ induces a place $w_1 \mid p$ of $L$ distinct from both $w$ and $\bar{w}$ (`lines 238-265`).
3. **Kummer residue-growth and Iwahori weight change (`ResidueBoundSplitField:248-412`, `GrunwaldWangStep:830-1029`):** By lifting-the-exponent (`pow_step`, `powLem_holds`, `lines 269-316`), $p^m \mid q - 1 \implies p^{m+a} \mid q^{p^a} - 1$, and once $p^N \mid q_L(P) - 1$ at $p \notin P$, both tame inertia (`mem_gal_cyclotomic_of_mem_inertia`, `line 237`) and Frobenius $\varphi$ (`z^{q} = z`, `lines 257-262`) fix $\zeta_{p^N}$, proving $\operatorname{loc}_L(P) \le \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}(\zeta_{p^N}))$ (`cycLoc_holds`, `line 248`). In `GrunwaldWangStep:830-1029`, chaining a $p$-tower `L_1a` (making $p^{k'+n} \mid q(P) - 1$ on bad places $U$ so Iwahori-fixed vectors exist and local Galois groups fix $\zeta_{p^{k'+n}}$, `lines 896-918`) with an $\ell$-tower `L_1` (making $q(P) \ge p^{k'}$ above $p$, `lines 920-933`), running Iwahori weight change `hW2C` (`line 943`), and killing residual principal-series ramification over a final avoidance tower `L_2` (`hKill`, `hTow`, `lines 945-1012`) proves `iwahoriWeightChange_holds` (`line 1021`).

---

## 5. What we learn

1. **Purely algebraic proof that unramified CM fields have $[F^+ : \mathbb{Q}] \ge 2$ (`UnramifiedCMField:109`).** Without invoking Minkowski's geometry-of-numbers discriminant bound or analytic class-number formulas, rank-$2$ $\mathbb{Z}$-module duality shows that any unramified quadratic CM field over $\mathbb{Q}$ would have an anti-invariant unit $\delta = \bar{\theta} - \theta \in \mathcal{O}_F^\times$ whose square $\delta^2 = t^2 - 4n \in \{\pm 1\}$ is impossible modulo $4$ and modulo $2$.
2. **Explicit biquadratic inertia witnesses for Galois avoidance (`BiquadraticExtension:84`).** Picking two primes $q_1, q_2 \equiv 3 \pmod 4$ ($q_1 \equiv 7 \pmod 8$) unramified in $F \cdot Y$ supplies inertia elements $g_1, g_2 \in \operatorname{Gal}(\overline{\mathbb{Q}} / F \cdot Y)$ generating $\operatorname{Gal}(F(\sqrt{-q_1}, \sqrt{-q_2}) / F)$ directly, giving a constructive one-step upgrade into `PolarisedDeformation.Fd` disjoint from any avoidance field $Y$.

---

## 6. Human sources

- L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $l$-adic lifts of automorphic mod $l$ Galois representations*, Publications Mathematiques de l'IHES, Tome 108 (2008), pp. 1-181.
- T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of weight*, Annals of Mathematics (2) 179 (2014), no. 2, pp. 501-609.
- R. Taylor, *Automorphy for some $l$-adic lifts of automorphic mod $l$ Galois representations. II*, Publications Mathematiques de l'IHES, Tome 108 (2008), pp. 183-239.

*Notes on attribution and novelty:*
- Solvable CM base-change towers linearly disjoint from Galois avoidance fields (`fdUp_holds`, `exists_field_split_completely_over`, `auxiliaryTowerImplication_holds`) and Iwahori change-of-weight base-change reductions (`iwahoriWeightChange_holds`) formalize and refine the solvable CM base-change andGrunwald--Wang avoidance reductions of Clozel, Harris, and Taylor (2008, Section 4) and Barnet-Lamb, Gee, Geraghty, and Taylor (2014, Sections 1-4).
- Patched locally algebraic weight-kernel operators over $S_\infty = \mathcal{O}_E[[X_1, X_2]]$ (`opK`, `IsKernelOfWeight` in `CongruenceUnits:749-755`) follow Taylor's Ihara-avoidance / locally algebraic patching formalism (Taylor 2008, Sections 2-3; Clozel, Harris, and Taylor 2008, Section 2).

---
