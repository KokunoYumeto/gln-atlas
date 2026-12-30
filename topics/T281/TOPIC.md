# T281: `ArtinConjecture.AllFieldsProofs.HomologicalAlgebra`

*Written by `Gemini 4 Carbon at high effort` (`w01`, Phase 2 proof walkthrough).*

## 1. What the topic builds and why

`ArtinConjecture.AllFieldsProofs.HomologicalAlgebra` (`88` files, `9,706` lines, `805` declarations) proves unconditional, uniform virtual cohomological dimension bounds depending only on $(N, [K : \mathbb{Q}], |S|)$ for all $S$-arithmetic subgroups $\Gamma \le \mathrm{GL}_N(K)$ over number fields $K$, together with Koszul and Hochschild--Serre graded-polynomial resolutions for unipotent-radical group cohomology on parabolic subgroups.

Within `out/MAP.md` (`MAP_3.md`, `ArtinConjecture` group), `T281` imports `T423` (`AllFieldsProofs.Lattices`, `9` edges), `T081` (`AllFields.Complexes`, `7`), `T029` (`7`), `T434` (`AllFieldsProofs.Adeles` -- Minkowski level-$3$ torsion-freeness, `5`), and `T011` (`4`), and is wired directly into `T589` (`AllFieldsProofs.Assembly`, `10` edges, `EfAuto.Step34`), `T232` (`AllFields.Lifts`, `16`), `T264` (`AllFieldsProofs.AutomorphicForms`, `6`), and `T011` (`AllFields.EveryField` -- Exit EF). Across the live graph, `791 / 805` declarations (`87 / 88` modules) reach Exit EF, feeding `23` of the `29` `Results.*` theorems (`18` of `26` non-alias theorems by import closure, including `Results.artin_L_entire`, `Results.galois_to_automorphic`, `Results.automorphic_to_galois`, and `Results.functoriality_all_representations`).

---

## 2. The definitions

- **Acyclic Homological-Dimension Predicates `OfInjective`, `OfFiniteIndex`, `Rat`, and `Arith`** (`ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Statement:9`, `ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Statement:13`, `ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Statement:17`, `ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Statement:21`):
  Writing `HomologicalDimensionLEOnAcyclic Gamma b` for the vanishing of $H_i(\Gamma, A) = 0$ in all degrees $i > b$ on every $\mathbb{Z}[\Gamma]$-module $A$ whose restriction to every *finite* subgroup $F \le \Gamma$ is acyclic in degrees $> 0$ (`Vanishes (rho.comp F.subtype) 0`), the four main propositions assert:
  - `OfInjective` (`line 9`): `HomologicalDimensionLEOnAcyclic` descends along any injective group homomorphism $\iota : \Delta \hookrightarrow \Gamma$ with the *same* bound $b$;
  - `OfFiniteIndex` (`line 13`): For any countable group $\Gamma$ and finite-index subgroup $\Delta \le \Gamma$, if $H_i(\Delta, A) = 0$ for all $i > b$ and all $\mathbb{Z}[\Delta]$-modules $A$ (`HomologicalDimensionLE Delta b`), then `HomologicalDimensionLEOnAcyclic Gamma b` holds with the *same* bound $b$ (not merely $(b+1)[\Gamma:\Delta]$!);
  - `Rat` (`line 17`): For every $N, r \in \mathbb{N}$ there exists $b = b(N, r)$ such that `HomologicalDimensionLEOnAcyclic (GL_N(\mathbb{Z}[1/n])) b` holds whenever $n \ge 1$ has $\le r$ distinct prime factors;
  - `Arith` (`line 21`): For every $N, n, r \in \mathbb{N}$ there exists $b = b(N, n, r)$ such that for every number field $K$ with $[K : \mathbb{Q}] \le n$, every finite set $S$ of $|S| \le r$ finite places of $K$, and every subgroup $\Gamma \le \mathrm{GL}_N(K)$ with uniformly bounded denominators outside $S$ ($\exists c \in K^\times,\; \forall \gamma \in \Gamma,\; \forall v \notin S,\; |c \gamma_{i,j}|_v \le 1$), `HomologicalDimensionLEOnAcyclic Gamma b` holds.
  *Comparison with classical notion:* Constructive integral-homology formulation of Borel--Serre's virtual cohomological dimension bound on $S$-arithmetic groups: testing `HomologicalDimensionLEOnAcyclic` on modules acyclic over finite subgroups isolates virtual cohomological dimension directly without requiring $\Gamma$ itself to be torsion-free, and `OfFiniteIndex` recovers Serre's finite-index invariance of virtual cohomological dimension on finite-subgroup-acyclic modules!

- **Nakayama--Rim Finite-Group Criterion `NakayamaRim` and Scalar-Restriction Embedding `ArithEmbed`** (`ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Statement:38`, `ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Statement:53`):
  - `NakayamaRim` (`line 38`): If a $\mathbb{Z}[F]$-module $A$ over a finite group $F$ has vanishing positive homology over *every* subgroup $H \le F$, then every norm-zero element ($\sum_{g \in F} g \cdot a = 0$) lies in the augmentation submodule $I_F A = \operatorname{span}_{\mathbb{Z}}\{g x - x\}$ (i.e., $\widehat{H}^{-1}(F, A) = 0$).
  - `ArithEmbed` (`line 53`): Any $S$-bounded-denominator subgroup $\Gamma \le \mathrm{GL}_N(K)$ embeds injectively into $\mathrm{GL}_{N [K:\mathbb{Q}]}(\mathbb{Z}[1/n])$ for some $n \neq 0$ with $|\operatorname{primeFactors}(n)| \le |S|$.

- **Parabolic Unipotent-Radical Koszul and Polynomial Resolutions `CutNCohKosL` and `CutPolResG`** (`ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.KoszulCohomology:10`, `ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.GradedPolynomialResolution:6`):
  Equate arithmetic unipotent-radical kernel cohomology with the Koszul differential complex (`koszulDifferentialMatrix U`) on polynomial forms and assemble Hochschild--Serre graded-polynomial annihilation across parabolic steps.

---

## 3. The main theorems

1. **Unconditional Proof of `OfInjective`, `OfFiniteIndex`, `Rat`, and `Arith` (`Dim.homologicalDimension_bounds`)** (`ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Main:56`):
   $$\mathtt{OfInjective} \;\wedge\; \mathtt{OfFiniteIndex} \;\wedge\; \mathtt{Rat} \;\wedge\; \mathtt{Arith}$$
   holds unconditionally (exporting `ofInjective_closed`, `ofFiniteIndex_closed`, `rat_closed`, and `arith_closed` on `lines 61-64`).

2. **Nakayama--Rim Tate-$H^{-1}$ Vanishing (`nakayamaRim_holds`) and Coinduced Dimension Shifting (`shiftUp_holds`)** (`ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.AcyclicModules.NakayamaRim:186`, `ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.AcyclicModules.DimensionShifting:70`):
   - `nakayamaRim_holds : NakayamaRim` (`NakayamaRim:186`);
   - `shiftUp_holds : SomeBound -> NakayamaRim -> MackeyInd -> OfFiniteIndex` (`DimensionShifting:70`), sharpening the coarse tensor-induction bound $B = (b+1)[\Gamma : \Delta]$ (`SomeBound`) all the way down to $b$.

3. **Bruhat--Tits Lattice Prime-Factor Induction (`hDim_away`, `ratStep_holds`) and Weil-Restriction Integral Embedding (`embed_of_bounded`, `arithEmbed_holds`)** (`ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.RationalInduction:17`, `ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.IntegralEmbedding:10`, `ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.IntegralEmbedding:178`):
   - (`hDim_away`): If $\mathrm{GL}_N(\mathbb{Z})$ has acyclic homological dimension $\le b_0$, then $\mathrm{GL}_N(\mathbb{Z}[1/n])$ has acyclic homological dimension $\le b_0 + r N$ whenever $|\operatorname{primeFactors}(n)| \le r$;
   - (`arithEmbed_holds`): Every $S$-bounded-denominator subgroup $\Gamma \le \mathrm{GL}_N(K)$ embeds injectively into $\mathrm{GL}_{N [K:\mathbb{Q}]}(\mathbb{Z}[1/n])$ with $|\operatorname{primeFactors}(n)| \le |S|$.

4. **Unipotent-Radical Koszul and Graded-Polynomial Resolutions (`cutNCohKosL_holds` and `cutPolResG_holds`)** (`ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.KoszulCohomology:10`, `ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.GradedPolynomialResolution:6`):
   Prove `CutNCohKosL` and `CutPolResG` unconditionally.

---

## 4. The proofs, worked through

### Proof 1: Nakayama--Rim Sylow Induction and Coinduced Dimension Shifting from $(b+1)[\Gamma:\Delta]$ Down to $b$ (`NakayamaRim`, `DimensionShifting`, `InjectiveHomomorphismMackey`)

*Conceptual idea.* How does one bound the virtual homological dimension of $\mathrm{GL}_N(\mathbb{Z})$ without differential geometry on $\mathrm{GL}_N(\mathbb{R})/O(N)$? First (`bridge_closed`, `Main:43`), the Minkowski level-$3$ congruence subgroup $\Delta = \ker(\mathrm{GL}_N(\mathbb{Z}) \to \mathrm{GL}_N(\mathbb{Z}/3\mathbb{Z}))$ is torsion-free (`minkowskiLevelThreeTorsionFree_holds`) and acts freely on a finitely dominated space, giving an honest finite homological dimension $b$ for $\Delta$. Next, multiplicative Rim/tensor induction (`TensorInduction`) takes a length-$b$ resolution over $\Delta$ to a signed tensor-induced resolution over $\Gamma = \mathrm{GL}_N(\mathbb{Z})$ of coarse length $B = (b+1)[\Gamma : \Delta]$ (`SomeBound`)! Finally, `DimensionShifting.shift` uses the short exact sequence $0 \to X \to \operatorname{Coind}_\Delta^\Gamma(X|_\Delta) \to X_3 \to 0$ and `NakayamaRim` to show that $X_3$ *remains* acyclic on finite subgroups, shifting the coarse ceiling $B$ down by $1$ repeatedly until $H_i(\Gamma, X) = 0$ for *all* $i > b$!

*Step-by-step derivation:*
1. **Injective subgroup descent (`InjectiveHomomorphismMackey:19-43`):** If $\iota : \Delta \hookrightarrow \Gamma$ is injective and $A$ is acyclic on finite subgroups of $\Delta$, Mackey's formula (`MackeyInd`) makes $\operatorname{Ind}_{\iota(\Delta)}^\Gamma(A)$ acyclic on finite subgroups of $\Gamma$, so $H_i(\Delta, A) \cong H_i(\Gamma, \operatorname{Ind}_{\iota(\Delta)}^\Gamma A) = 0$ for $i > b$ by Shapiro's lemma (`groupHomology.indIso`).
2. **Nakayama--Rim via $p$-group cyclic extensions and Sylow coprimality (`NakayamaRim:25-183`):**
   - For a finite $p$-group $H$ of order $p^{n+1}$ (`good_pgroup`, `lines 70-153`), Sylow's theorem produces a subgroup $Q' \le H$ of index $p$, automatically normal (`Subgroup.normal_of_index_eq_minFac_card`, `line 99`) with cyclic quotient generated by $t \in H \setminus Q'$. `good_step` (`lines 25-68`) embeds $A$ into $\operatorname{Ind}_1^F(A)$ with kernel `kerRep rho`, uses $H_2(H, A) = 0$ (`hex2`) to deduce $H_1(H, \ker\varepsilon) = 0$ (`hexK`), and decomposes $\sum_{h \in H} h = \sum_{q \in Q} q \circ \sum_{j=0}^{p-1} t^j$ (`PowerSumMap`, `lines 144-151`) to lift `Good rho Q` to `Good rho H`.
   - For an arbitrary finite group $F$ (`mem_aug`, `lines 167-183`), let $a \in A$ satisfy $\sum_{g \in F} g a = 0$ and let $d$ be the additive order of $[a] \in A / I_F A$. For *every* prime $p$, picking a Sylow $p$-subgroup $P \le F$, `good_pgroup` gives `Good rho P`, and `index_smul_mem` (`lines 155-165`: writing $\sum_{g \in F} g a = \sum_{h \in P} h (\sum_{q \in F/P} q^{-1} a) = 0$ puts $\sum_{q \in F/P} q^{-1} a \in I_P A \subseteq I_F A$, and subtracting $\sum_q (q^{-1} a - a) \in I_F A$ leaves $[F : P] \cdot a \in I_F A$!) implies $d \mid [F : P]$. Since $p \nmid [F : P]$, no prime divides $d$, forcing $d = 1$ and $a \in I_F A$ (`lines 178-182`)!
3. **Coinduced dimension shifting (`DimensionShifting:23-74`):** Embed any finite-subgroup-acyclic $X \in \operatorname{Rep}_{\mathbb{Z}}(\Gamma)$ into $X_2 := \operatorname{Coind}_\Delta^\Gamma(X|_\Delta) \cong \operatorname{Ind}_\Delta^\Gamma(X|_\Delta)$ (`emb_injective`, `Rep.indCoindIso`, `lines 17, 56`) with cokernel $X_3$. In `ac_coker` (`lines 23-41`), restricting $0 \to X \to X_2 \to X_3 \to 0$ to any finite subgroup $F \le \Gamma$ gives a long exact homology sequence where $H_{j+1}(F, X_2) = 0$ and (for $j > 0$) $H_j(F, X) = 0$; at $j = 0$, injectivity of $H_0(F, X) \to H_0(F, X_2)$ (`mono_map_zero`, `line 35`) follows directly from `NakayamaRim`! Thus $X_3$ is *also* acyclic on all finite subgroups! Now for $i > b$, $H_i(\Gamma, X_2) \cong H_i(\Delta, X|_\Delta) = 0$ by Shapiro's lemma (`lines 60-62`), so the connecting map gives $H_{i+1}(\Gamma, X_3) \twoheadrightarrow H_i(\Gamma, X)$; inducting `n` steps down from the coarse bound $B = (b+1)[\Gamma:\Delta]$ (`shift`, `lines 43-66`) forces $H_i(\Gamma, X) = 0$ for every $i > b$.

---

### Proof 2: Bruhat--Tits Lattice Step (`RationalInduction`) and Weil-Restriction Integral Lattice Stabilization (`IntegralEmbedding`)

*Step-by-step derivation:*
1. **Adding $N$ per inverted prime (`RationalInduction:17-62`):** By induction on $r \ge |\operatorname{primeFactors}(n)|$: if $n = 1$, $\mathrm{GL}_N(\mathbb{Z}[1/1]) \hookrightarrow \mathrm{GL}_N(\mathbb{Z})$ (`AwayOne`) gives bound $b_0$. For $n = \ell^k n'$ ($\ell \nmid n'$, $k \ge 1$), $|\operatorname{primeFactors}(n')| \le r$, and `Lattice` (`lattice_closed`, `Main:47`, the Bruhat--Tits lattice simplex chain complex of length $N$ at prime $\ell$) supplies an acyclic length-$N$ permutation resolution of $\mathrm{GL}_N(\mathbb{Z}[1/(\ell^k n')])$ whose cell stabilizers embed into $\mathrm{GL}_N(\mathbb{Z}[1/n'])$. By `ActionFin` (`actionFin_closed`) and the induction hypothesis $b_0 + r N$, the homological dimension increases by at most $+N$ to $b_0 + (r+1)N$ (`lines 53-61`).
2. **Embedding $S$-bounded subgroups of $\mathrm{GL}_N(K)$ into $\mathrm{GL}_{N [K:\mathbb{Q}]}(\mathbb{Z}[1/n])$ (`IntegralEmbedding:10-250`):**
   - Given $S \subset \operatorname{Spec}(\mathcal{O}_K)$, let $n = \prod_{q \in p(S)} q \neq 0$ be the product of residue characteristics of places in $S$ (`exists_level`, `lines 113-130`), so $|\operatorname{primeFactors}(n)| \le |S|$ and $n \in \mathfrak{p}_v$ for all $v \in S$.
   - Via a $\mathbb{Z}$-integral basis $b$ of $\mathcal{O}_K$ (`integralBasis K`), left multiplication embeds $\Gamma \le \mathrm{GL}_N(K)$ injectively into $\mathrm{GL}_{N [K:\mathbb{Q}]}(\mathbb{Q})$ (`\Phi`, `\rho`, `lines 204-212`). Since $c^{-1} \in K$ is algebraic over $\mathbb{Z}$, some $0 \neq q \in \mathbb{Z}$ makes $q c^{-1}$ integral (`line 215`). For every $\gamma \in \Gamma$ and $v \notin S$, $|c \gamma_{i,j}|_v \le 1$, so clearing valuations at the finitely many places $v \in S$ by a power $n^m$ (`clear_away`, `lines 132-165`) makes $n^m (c \gamma_{i,j}) \in \mathcal{O}_K$, hence $q \cdot (\rho(\gamma))_{(i,a),(j,a')} \in \mathbb{Z}[1/n] =: R$ with uniform scalar multiplier $q \neq 0$ (`lines 221-245`)!
   - Because $R = \mathbb{Z}[1/n]$ is a **principal ideal domain** (`isPrincipal_away`, `line 97`), `embed_of_bounded` (`lines 10-95`) defines the $\Gamma$-invariant $R$-submodule $L := \{x \in R^{N d} : \forall \gamma \in \Gamma,\; \rho(\gamma) x \in R^{N d}\} \subseteq R^{N d}$, notes $q R^{N d} \subseteq L \subseteq R^{N d}$ (`hkL`, `line 34`), deduces that $L$ is a *free* $R$-module of exact rank $N d = N [K:\mathbb{Q}]$ (`Module.finBasis R L`, `hrank`, `lines 80-90`), and conjugates $\rho$ by a basis of $L$ to obtain an injective homomorphism $\Gamma \hookrightarrow \mathrm{GL}_{N [K:\mathbb{Q}]}(\mathbb{Z}[1/n])$!

---

## 5. What we learn

1. **PID invariant-lattice conjugation turns *arbitrary* bounded-denominator subgroups into $S$-integral matrix groups (`embed_of_bounded`, `IntegralEmbedding:10-95`).** Notice that `Arith` does *not* assume $\Gamma$ is commensurable with $\mathrm{GL}_N(\mathcal{O}_{K, S})$: $\Gamma$ can be *any* subgroup of $\mathrm{GL}_N(K)$ whose entries have denominators outside $S$ bounded by a single scalar $c \in K^\times$! After Weil restriction to $\mathrm{GL}_{N d}(\mathbb{Q})$, $R = \mathbb{Z}[1/n]$ is a PID, so $L = \{x \in R^{Nd} : \Gamma x \subseteq R^{Nd}\}$ is automatically free of rank $Nd$ (sandwiched between $q R^{Nd}$ and $R^{Nd}$), embedding $\Gamma$ into $\mathrm{GL}_{Nd}(\mathbb{Z}[1/n])$ in 85 lines.
2. **Explicit quantitative formula $b(N, d, r) = b_0(N d) + r (N d)$ via Bruhat--Tits prime-by-prime lattice complexes (`RationalInduction:17-62`).** Each rational prime $\ell \mid n$ adds at most the Bruhat--Tits building dimension $N d$ to the base integral virtual homological dimension $b_0(N d)$ of $\mathrm{GL}_{N d}(\mathbb{Z})$, while coinduced Nakayama--Rim dimension shifting (`DimensionShifting:43`) recovers the *exact* level-$3$ torsion-free bound $b_0(N d)$ without losing the index factor $[\mathrm{GL}_{Nd}(\mathbb{Z}) : \Gamma(3)]$.

---

## 6. Human sources

- A. Borel and J.-P. Serre, *Corners and arithmetic groups*, Commentarii Mathematici Helvetici 48 (1973), pp. 436-491; and *Cohomologie d'immeubles et de groupes $S$-arithmetiques*, Topology 15 (1976), no. 3, pp. 211-232.
- J.-P. Serre, *Cohomologie des groupes discrets*, in *Prospects in Mathematics (Proc. Sympos., Princeton Univ., Princeton, N.J., 1970)*, Annals of Mathematics Studies, No. 70, Princeton University Press, Princeton, NJ, 1971, pp. 77-169.
- T. Nakayama, *On modules of trivial cohomology over a finite group*, Illinois Journal of Mathematics 1 (1957), pp. 36-43; and D. S. Rim, *Modules over finite groups*, Annals of Mathematics (2) 69 (1959), pp. 700-712.
- H. Minkowski, *Zur Theorie der positiven quadratischen Formen*, Journal fur die reine und angewandte Mathematik 101 (1887), pp. 196-202.

*Notes on attribution and novelty:*
- Finiteness of virtual cohomological dimension of $S$-arithmetic groups by combining symmetric-space/level-$3$ torsion-free bounds with Bruhat--Tits building complexes at primes in $S$ goes back to Serre (1971) and Borel and Serre (1973, 1976), using Minkowski's level-$3$ torsion-freeness theorem (Minkowski 1887).
- `NakayamaRim` (`NakayamaRim:186`) and multiplicative tensor-induction + coinduced dimension shifting (`TensorInduction`, `DimensionShifting:43-74`) formalize the Nakayama--Rim cohomological triviality theorem (Nakayama 1957; Rim 1959) and Serre's theorem on equality of virtual cohomological dimension across finite-index extensions (Serre 1971, Theorem 1), adapted directly to modules acyclic on finite subgroups (`HomologicalDimensionLEOnAcyclic`).

---
