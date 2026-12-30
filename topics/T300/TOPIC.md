# T300: `ArtinConjecture.AllFieldsProofs.DeformationComponents`

*Written by `Gemini 4 Carbon at high effort` (`w01`, Phase 2 proof walkthrough).*

## 1. What the topic builds and why

`ArtinConjecture.AllFieldsProofs.DeformationComponents` (`95` files, `8,385` lines, `548` declarations) computes the exact Krull dimension of geometrically irreducible local crystalline Galois deformation components (`IsComp`) by identifying them with minimal-prime quotients of Kisin's universal crystalline lifting rings, and concatenates weight-varying local crystalline families (`DilationQuotientFamily`) to move representations off ordinary components and join Frobenius-parameter loci (`ST.three`, `ST.cor`).

Within `out/MAP.md` (`MAP_3.md`, `ArtinConjecture` group), `T300` has `99` outgoing and `101` incoming import edges with `T109` (`AllFieldsProofs.CrystallineLifting`) and feeds `EveryFieldAutomorphy.LocalPath` inside `T011` (`AllFields.EveryField` -- Exit EF). Across the live declaration graph, `532 / 548` declarations (`95 / 95` modules -- 100% module reach) reach Exit EF, feeding `23` of the `29` `Results.*` theorems (`18` of `26` non-alias theorems by import closure, including `Results.artin_L_entire`, `Results.galois_to_automorphic`, `Results.automorphic_to_galois`, and `Results.functoriality_all_representations`).

---

## 2. The definitions

- **Geometrically Irreducible $\mathcal{O}_E$-Domains `GeomIrr` and Crystalline Components `IsComp`** (`ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Defs:45`, `ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Defs:49`):
  - For a complete Noetherian local $\mathcal{O}_E$-domain $B \in \mathtt{Dom}(E)$ (`IntegerSubring_2 E`), `bar b : \overline{\mathbb{Q}}_p \otimes_{\mathcal{O}_E} B \to \overline{\mathbb{Q}}_p` evaluates $B$-factors along a $\overline{\mathbb{Q}}_p$-valued point $b \in B.\mathrm{Pt}$; `GeomIrr B` (`line 45`) asserts that if $\operatorname{bar}_b(c)\operatorname{bar}_b(d) = 0$ for all $b \in B.\mathrm{Pt}$, then $\operatorname{bar}_b(c) = 0$ for all $b$ or $\operatorname{bar}_b(d) = 0$ for all $b$.
  - `IsComp K m X rho` (`line 49`) asserts that $\rho : G_{\mathcal{K}} \to M_{n+1}(X)$ is an integral residually-controlled Galois lift (`IsLift rho`) whose specialization `toL (pt rho x)` at every $x \in X.\mathrm{Pt}$ is crystalline of Hodge--Tate weight tuple $m$ (`IsCrys`), $X$ satisfies `GeomIrr X`, the matrix entries $\rho(s)_{i,j}$ $\mathfrak{m}_X$-adically topologically generate $X$ over $\mathcal{O}_E$ (`gen`), and $(X, \rho)$ is **maximal** (`max`): any crystalline family $(B, \rho')$ over $E' \ge E$ sharing *one* $\overline{\mathbb{Q}}_p$-point with $(X, \rho)$ has *every* $b \in B.\mathrm{Pt}$ realized inside $X.\mathrm{Pt}$.
  *Comparison with classical notion:* Formalizes an irreducible component of Kisin's generic-fiber framed crystalline lifting space $\operatorname{Spec} R_{\bar{\rho}}^{\square, \mathrm{crys}, \mathbf{v}}[1/p]$ via an integral complete local domain $X$ carrying a dense point-evaluation structure `X.Pt` and maximality under overlapping crystalline families.

- **Dilation-Quotient Families `DilationQuotientFamily`, `IsCrysFam`, and `crystallineFamilyDimension`** (`ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Defs:75`, `ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Defs:94`, `ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Defs:97`):
  - For a uniformizer $\varpi \in \mathcal{O}_E$, `piM varpi B := (\varpi) \cdot \mathfrak{m}_B` (`line 66`). `DilationQuotientFamily C K varpi B w rho z` (`line 75`) packages a weight parameter $w \in \varpi \mathfrak{m}_B$, an $I$-tuple of lifts $\rho_u$ with $\rho_u(s) - I \in M_N(\varpi \mathfrak{m}_B)$, Frobenius marks $z_{u, i} - 1 \in \varpi \mathfrak{m}_B$, and $\mathfrak{m}_B$-adically dense generation by the $\varpi$-divided Blowup/Dilation ratios $w/\varpi$, $(z_{u,i}-1)/\varpi$, and $(\rho_u(s)-I)_{i,j}/\varpi$ (`TopGen`, `line 68`).
  - `IsCrysFam w rho z` (`line 94`) asserts density in $B.\mathrm{Pt}$ of crystalline points `CrysPt` where $b.f(w) = w' \in \mathbb{N}$ ($(p^2 - 1) \mid w'$) and each $\rho_u|_b$ is crystalline of weight `hodge C w'` with Frobenius eigenvalues `psiRoots C K w' (b.f \circ z_u)`.
  - `crystallineFamilyDimension C K I` (`line 97`) is the expected multi-family Kisin dimension:
    $$|I| \cdot \left(N^2 + [\mathcal{K} : \mathbb{Q}_p] \frac{N(N - 1)}{2}\right), \qquad N = C.N.$$

---

## 3. The main theorems

1. **Kisin Quotient Identification and Exact Crystalline Component Dimension (`componentKisinQuotient`, `componentDimension_rank`, and `comp_dim`)** (`ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentDimension.UniversalMap:49`, `ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentDimension.RankComputation:188`, `ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Dimension:18`):
   - (`componentKisinQuotient`): Every crystalline component `IsComp K m X rho` over $E$ is isomorphic (`RingHom.quotientKerEquivOfSurjective`) to $R_{\mathrm{Kisin}} / \mathfrak{q}$ for a minimal prime $\mathfrak{q}$ of Kisin's universal crystalline lifting ring `kr.R`, hence $\dim(R_{\mathrm{Kisin}} / \mathfrak{q}) \le \dim X$ (with equality by isomorphism).
   - (`componentDimension_rank`): For strictly increasing regular Hodge--Tate weights `hodge C w` (`strictMono_hodge`), the flag/filtration inversion count equals $\binom{N}{2} = N(N-1)/2$ at every embedding (`inv_map_of_strictMono`), bounding Kisin's dimension formula cleanly across $[\mathcal{K} : \mathbb{Q}_p]$ embeddings.
   - (`comp_dim`): Proves `ST.comp_dim` unconditionally, computing the Krull dimension of every crystalline component `IsComp K (hodge C w) X rho` after finite scalar extension.

2. **Weight-Varying Path Concatenation Leaving Ordinary Components (`CrystallinePath.three` and `CrystallinePath.cor`)** (`ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Main:20`, `ArtinConjecture.AllFieldsProofs.DeformationComponents.Corollary.Main:13`):
   Prove `ST.three` (`Families.Statements:146`, establishing `OrdinaryTupleProperty C K w_1 V'` whenever two-family uniqueness `TwoCrystallineFamiliesAt` holds at $(w_1, V')$ and $(0, V_\infty)$ and a dilation family of Krull dimension $\ge \operatorname{crystallineFamilyDimension}(C, \mathcal{K}, I) + 2$ bridges $(w_1, V')$ to $(0, V_\infty)$) and `ST.cor` (`EveryFieldAutomorphy.LocalPath.PathConcatenation`).

---

## 4. The proofs, worked through

### Proof 1: Identifying Maximal Crystalline Components with Minimal Primes of Kisin Rings (`UniversalMap`, `RankComputation`, `Dimension`)

*Conceptual idea.* Suppose $(X, \rho)$ is an abstract crystalline component (`IsComp`). Universal property of Kisin's ring `kr.R` gives an $\mathcal{O}_E$-algebra homomorphism $f : \mathrm{kr}.R \to X$ classifying $\rho$. Three non-trivial commutative-algebra steps turn $f$ into an isomorphism $\mathrm{kr}.R / \mathfrak{q} \xrightarrow{\sim} X$ for a *minimal* prime $\mathfrak{q}$ of $\mathrm{kr}.R$:
1. $f$ is a *local* surjective homomorphism (`hloc`, `hmax`, `hsurj`) by ultrametric norm-strictness at $\overline{\mathbb{Q}}_p$-points (`norm_lt`) and Nakayama's lemma on $\mathfrak{m}_X / \mathfrak{m}_X^2$;
2. Since $X$ is a domain, $\ker(f)$ is prime and contains some minimal prime $\mathfrak{q} \triangleleft \mathrm{kr}.R$;
3. Passing to $B := \mathrm{kr}.R / \mathfrak{q}$, $B$ is itself a crystalline family sharing the point $x_0 \in X.\mathrm{Pt}$ with $X$, so **maximality** (`hX.max`) of $(X, \rho)$ forces every $\overline{\mathbb{Q}}_p$-point of $\mathrm{kr}.R / \mathfrak{q}$ to factor through $X$, which by Zariski density of $\overline{\mathbb{Q}}_p$-points (`B.dense`) and dense topological generation (`ext_dense`) forces $\ker(f) \le \mathfrak{q}$, hence $\ker(f) = \mathfrak{q}$!

*Step-by-step derivation:*
1. **Ultrametric point norms force `IsLocalHom f` and surjectivity (`UniversalMap:12-98`):** For any local $\mathcal{O}_E$-algebra $B$ and point $g : B \to \overline{\mathbb{Q}}_p$, if $a \in \mathfrak{m}_B$ had $\|g(a)\| \ge 1$, then $g(a)^{-1}$ would be integral over $\mathcal{O}_E$ (`DomainFamilyAlgebra.integral`), satisfying a monic polynomial $q(g(a)^{-1}) = 0$; reversing $q$ expresses $1 \in a B$ up to units (`isUnit_one_sub_self_of_mem_nonunits`), contradicting $a \notin B^\times$ (`norm_lt`, `lines 12-21`)! Applying `norm_lt` to $x_0 \circ f$ proves `IsLocalHom f` (`lines 59-67`). Using dense generation `hX.gen x 2` modulo $\mathfrak{m}_X^2$, `Submodule.le_of_le_smul_of_le_jacobson_bot` proves $f(\mathfrak{m}_{\mathrm{kr}.R})X = \mathfrak{m}_X$ (`hmax`, `lines 68-85`), and Hausdorff completeness of $X$ gives surjectivity of $f$ (`hsurj`, `lines 86-97`).
2. **Maximality + `ext_dense` force $\ker f = \mathfrak{q}$ (`UniversalMap:99-149`):** Pick a minimal prime $\mathfrak{q} \le \ker f$ (`line 100`) and set $B = \mathrm{kr}.R / \mathfrak{q}$ with induced crystalline family $\rho'$. Composing $x_0 : X \to \overline{\mathbb{Q}}_p$ with $\bar{f} : B \to X$ produces a common point `meet : pt rho' (B.ptOf g0) = pt rho x0` (`lines 119-121`), so `hX.max` gives for every $b \in B.\mathrm{Pt}$ a matching $x \in X.\mathrm{Pt}$ with $\operatorname{pt}(\rho', b) = \operatorname{pt}(\rho, x)$ (`line 122`). Since `kr.R` is Noetherian and $\mathfrak{m}$-adically generated by the entries of `kr.rho`, `ext_dense` (`lines 32-46`, using Krull/Noetherian radical powers `exists_pow` to translate $\mathfrak{m}^j$-closeness into ultrametric $\varepsilon$-closeness in $\overline{\mathbb{Q}}_p$) proves $b.f \circ \pi_{\mathfrak{q}} = x.f \circ f$ on *all* of $\mathrm{kr}.R$ (`key`, `lines 123-136`)! Thus every $a \in \ker f$ vanishes at every $b \in B.\mathrm{Pt}$, so `B.dense` gives $a \in \mathfrak{q}$, proving $\ker f = \mathfrak{q}$ and $\mathrm{kr}.R / \mathfrak{q} \simeq X$ (`lines 138-147`).
3. **Counting Hodge--Tate inversions and assembling `comp_dim` (`RankComputation:43-214`, `Dimension:18-32`):** Because `C.kappa > 0`, `strictMono_hodge` (`RankComputation:43`) shows `hodge C w delta` is strictly increasing on $\mathrm{Fin}\,N$, so the pair-inversion count $\operatorname{inv}(\operatorname{map}(\operatorname{hodge})) = |\{(a, b) \in (\mathrm{Fin}\,N)^2 : a < b\}| = N(N-1)/2$ (`card_filter_pairs_lt`, `inv_map_of_strictMono`, `lines 51-75`). Injecting $\mathrm{Hom}_{\mathbb{Q}_p}(\mathcal{K}, \overline{\mathbb{Q}}_p)$ into the prime-inducing embeddings $\operatorname{Emb}_p(k, P)$ of a global number-field presentation $(k, P, j)$ (`RestrictedEmbedding`, `finrank_le_ncard_embeddings`, `lines 108-149`) gives `componentDimension_rank` (`line 188`). In `Dimension.comp_dim` (`lines 18-32`), passing to the finite compositum $E_1 = E \sqcup E_0 \sqcup E'_0$ (`componentDimension_baseChange`) and chaining `componentDimension_coefficientRing` (`hK`) with `componentKisinQuotient` (`hd`) proves `ST.comp_dim`.

---

### Proof 2: Leaving Ordinary Components via Weight-Varying Dilation Families (`Families.Statements`, `Families.Main`, `Corollary.Main`)

*Step-by-step derivation (`ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements:146-154` and `ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Main:20-21`):*
To connect an $I$-tuple of ordinary representations $V_0$ at weight $w = 0$ to companion crystalline representations on a positive-weight component $(X, \rho_X)$ at $w_1 > 0$, `three` (`Families.Main:20`) chains three spans of `DilationQuotientFamily` rings via `PathConcatenation.three_of`:
1. `lemma8` (`Statements:103`) builds a weight-$0$ crystalline dilation family connecting the ordinary tuple $(0, V_0, z_0)$ to the upper-triangular base representation $(0, V_\infty, \mathrm{marks})$;
2. Hypothesis `hZ` (`Statements:151`) supplies a weight-varying dilation family $Z$ of Krull dimension $\ge \operatorname{crystallineFamilyDimension}(C, \mathcal{K}, I) + 2$ (adding $+1$ for $\mathcal{O}_E$ and $+1$ for the varying weight parameter $w$!) passing through both $(0, V_\infty)$ and $(w_1, V')$;
3. `lemma7` (`Statements:123`, assembled from `l7_field`, `l7_root`, `l7_split`, `l7_d`, `l7_dil`, `l7_image`, `prodFam`, `lemma4`, `lemma5a`) links $(w_1, V')$ inside the crystalline component $X$ containing companion representations (`ContainsCompanionCrystallineReps`), and uniqueness of dilation families at $(0, V_\infty)$ and $(w_1, V')$ (`TwoCrystallineFamiliesAt`, `h6inf`, `h6'`) glues the spans into `OrdinaryTupleProperty C K w_1 V'`, from which `cor` (`Corollary.Main:13`) deduces full local path concatenation.

---

## 5. What we learn

1. **Purely ultrametric proof that universal maps to point-dense domains are local (`LocalAlgebraPadicPointNorms.norm_lt`, `UniversalMap:12`).** Whenever a local $\mathcal{O}_E$-algebra $B$ admits an $\mathcal{O}_E$-algebra map $g : B \to \overline{\mathbb{Q}}_p$, integrality of $\{z \in \overline{\mathbb{Q}}_p : \|z\| \le 1\}$ over $\mathcal{O}_{\overline{\mathbb{Q}}_p}$ forces $\|g(a)\| < 1$ for *every* non-unit $a \in \mathfrak{m}_B$: otherwise $g(a)^{-1}$ satisfies a monic integral equation whose reversed polynomial makes $a$ invertible in the local ring $B$!
2. **Continuous weight parameter $w \in \varpi \mathfrak{m}_Z$ bridges positive crystalline weights $w_1 > 0$ down to $w = 0$ ordinary tuples (`DilationQuotientFamily`, `ST.three`).** Instead of changing Hodge--Tate weights only at fixed discrete specializations, embedding $w$ alongside $(\rho_u(s) - I)/\varpi$ in a $\varpi \mathfrak{m}_Z$-dilation algebra raises the family Krull dimension by $+1$ above `crystallineFamilyDimension` and connects $w_1 > 0$ companion crystalline components directly to $w = 0$ ordinary loci.

---

## 6. Human sources

- M. Kisin, *Potentially semi-stable deformation rings*, Journal of the American Mathematical Society 21 (2008), no. 2, pp. 513-546.
- T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor, *Potential automorphy and change of weight*, Annals of Mathematics (2) 179 (2014), no. 2, pp. 501-609.

*Notes on attribution and novelty:*
- Identification of framed regular-weight crystalline deformation components and their generic-fiber dimension $N^2 + [\mathcal{K}:\mathbb{Q}_p]\binom{N}{2}$ (`comp_dim`, `componentKisinQuotient`, `componentDimension_rank`) formalizes Kisin's dimension theorem for crystalline lifting rings (Kisin 2008, Theorem 3.3.4 and Corollary 3.3.8).
- Connecting crystalline representations to ordinary/diagonal base points (`IsComp`, `OrdinaryTupleProperty`, `ST.three`, `ST.cor`) builds on Taylor's potential diagonalizability framework in Barnet-Lamb, Gee, Geraghty, and Taylor (2014, Section 1.4), extended here via $\varpi \mathfrak{m}_B$-dilation families (`DilationQuotientFamily`) interpolating across varying weight integers $w' \equiv 0 \pmod{p^2 - 1}$.

---
