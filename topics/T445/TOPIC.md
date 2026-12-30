# T445: `AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces` --- Global Pro-$l$ Punctured-Line Recognition over Number Fields (All Primes $l$, Including $l = 2$) by Gluing Local $\mathbb{Q}_p$ Weight-$1$ Eigenform Realizations Across Dirichlet-Density-$1$ Places

*Walkthrough written by `Gemini 4 Carbon at high effort`.*

## 1. What the topic builds and why

`T445` (`AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces`, `29` files, `2,151` lines) proves the **local-to-global pro-$l$ punctured-line recognition theorem over an arbitrary number field $k$** (`densityOneProLTheorem_holds` at `AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Theorems:31`, proving `DensityOneProLTheorem` at `Statement:36`): for any $m \ge 1$ ($m + 3 \ge 4$ cusps), any compact profinite marked genus-$0$ extension $\mathrm{pr} : E \twoheadrightarrow G_k$ carrying unit difference classes $d_{i, j} \in \widehat{k}$ (`Dcl pr eps x d`, `Val (d i j)`), and any **Dirichlet-density-$1$ set $P$ of finite places of $k$** at which the local fiber-product pullback satisfies odd-$p$ degree-one Hodge--Tate and three-cusp weight-$1$ character admissibility (`IsAdmissibleDegreeOnePlace pr eps x v p` at `AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Defs:36`), there exist distinct global coordinates $z_0 = 0, z_1 = 1, z_2, \dots, z_{m+1} \in k$ realizing $z_j - z_i$ along $d_{i, j}$ such that **for EVERY prime $l$ (including $l = 2$!)**, the maximal pro-$l$ geometric quotient of $E$ is canonically isomorphic as a $G_k$-equivariant marked extension (with infinity cusp) to $\pi_1^{\mathrm{et}, (l)}(\mathbb{P}^1_k \setminus \{z_0, \dots, z_{m+1}, \infty\})$ (`IsLineGroupMarkedAtInfinity l pr eps x z iota`)!

Look at the crucial cross-characteristic feature of `T445`:
- The local $p$-adic profinite curve-recognition theorem (`T311 ProfiniteSurfaceGroup`) requires an **odd residue prime $p \ne 2$** (`IsAdmissibleDegreeOnePlace` enforces $p \ne 2$ and $N(v) = p$, so $k_v \cong \mathbb{Q}_p$).
- Yet the global conclusion `IsLineGroupMarkedAtInfinity l pr eps x z iota` holds for **all primes $l$, including $l = 2$**! How? Because `T445` uses the **full profinite** extension $E \twoheadrightarrow G_k$ to reconstruct a $\mathbb{Q}_p$-rational punctured line $\mathbb{P}^1_{\mathbb{Q}_p} \setminus \{y_0, \dots, y_{m+1}, \infty\}$ at every split odd prime $v \in P$ ($N(v) = p \ne 2$), pins its cross-ratios `uu y 0 j` identically to global elements $z_j \in k$ via coprime $(p - 1)$- and $p^a$-level Kummer rigidity (`exactPointFromLevels_holds` at `Theorems:16`), and then takes the **pro-$l$ quotient** at *any* prime $l$ ($l \ne p$ at almost all $v \in P$!) and glues the resulting local decomposition homomorphisms across $v \in P$ via Chebotarev/Dirichlet Frobenius density of $l$-adic cyclotomic congruence units (`decompositionElementsDense_holds` at `Theorems:26` and `gluingLocalExponents_holds` at `Theorems:30`)!

On the global route map (`out/MAP.md` Trunk D and `out/map/MAP_1.md`), `T445` imports `T306 MarkedLineExtensions`, `T311 ProfiniteSurfaceGroup`, and `T354 GenusZeroGluing`, and is imported directly by `T266 PuncturedLine`, `T410 CurveGroupPresentation`, and `T408 ThricePuncturedLine` (`[SC 3/4, RL 12/12, Forms 6/6, ProP 11/14, Tower 14/21]`), feeding `Results.Main.section_conjecture_theorem`.

---

## 2. The definitions

We inspect the exact Lean definitions in `DensityOnePlaces/Defs.lean` (`:1`--`46`) and `Statement.lean` (`:1`--`127`).

- **`AbsoluteGrothendieck.ProLQuotientsDensityOne.prT`, `CofinalWeightConditions`, `ThreeCuspCharactersOccur`, and `IsAdmissibleDegreeOnePlace`** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Defs:17, 20, 22, 36`):
  - Given $\mathrm{pr} : E \to G_k$ and a compatible embedding $\iota : \overline{k} \hookrightarrow \overline{\mathbb{Q}}_p$, `Gam pr p iota` is the fiber-product pullback $E \times_{G_k} G_{\mathbb{Q}_p}$ with projection `prT pr p iota : Gam pr p iota -> G_{Q_p}` (`:17`).
  - `CofinalWeightConditions pr p iota x'` (`:20`) requires every open subgroup $N \le \ker(\mathrm{prT})$ to contain an open subgroup $U \trianglelefteq \mathrm{Gam}$ normal in the whole extension whose pro-$p$ abelianization satisfies `{0, 1}` Hodge--Tate weight conditions `ProfiniteSurfaceGroupLocal.HypW p (prT pr p iota) x' U`.
  - `ThreeCuspCharactersOccur pr eps x p iota M` (`:22`--`29`) requires that for every mod-$M$ three-cusp character $l : E \to \mathbb{Z}/M\mathbb{Z}$ (`Tri pr x M l`), there exists a nonzero continuous additive map $w : \mathrm{Uab}(\mathrm{pr}, M) \to \mathbb{C}_p$ transforming on an open subgroup $W \le \mathrm{Gam}$ with **Hodge--Tate weight $1$** ($w(g_1 u g_1^{-1}) = \chi_{\mathrm{cyc}, p}(g_2) \cdot g_2(w(u))$), vanishing on $M$-th powers of all cusps $f x_c^M f^{-1}$, and transforming under geometric conjugation $f \in \ker(\mathrm{pr})$ by the root-of-unity eigenvalue $\iota(\varepsilon_M)^{l(f)}$!
  - `IsAdmissibleDegreeOnePlace pr eps x v p` (`:36`--`40`) combines: (1) $p \ne 2$, (2) `Imm v Q_[p] Padic.mulValuation` and $N(v) = p$ ($v$ is a degree-one place over $p$ so $k_v \cong \mathbb{Q}_p$), (3) cusp alignment `Same pr x p iota x'`, (4) `CofinalWeightConditions`, and (5) `ThreeCuspCharactersOccur` for every `IsCyclotomicLevel p M` (`:31`: $M = p - 1$ or $M = p^a$, $a \in \mathbb{N}$).
  - *Comparison & precision flag:* `IsAdmissibleDegreeOnePlace` is *new*: notice why it asks for `IsCyclotomicLevel p M` ($M = p - 1$ and $M = p^a$) rather than all $M \in \mathbb{N}_+$! In $\mathbb{Q}_p^\times$, roots of unity have order dividing $p - 1$, while wild $p$-power towers govern $1$-units $1 + p \mathbb{Z}_p$; testing $M = p - 1$ and $M = p^a$ suffices by Bezout coprimality + Fermat lifting (`CoprimeLevels.lean`) to pin cross-ratios in $\mathbb{Q}_p^\times$ without ever adjoining prime-to-$p(p-1)$ cyclotomic extensions!

- **`AbsoluteGrothendieck.ProLQuotientsDensityOne.LocalStepStatement`, `ExactPointFromLevels`, `DecompositionElementsDense`, `GluingLocalExponents`, and `DensityOneProLTheorem`** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Statement:12, 17, 25, 36, 101`):
  - `LocalStepStatement p` (`:12`): for $m \ge 1$, any admissible degree-one place $v \mid p$ admits an injective tuple $y : \mathrm{Fin}(m + 2) \to \mathbb{Q}_p$ satisfying `IsMarkedLineOverExtension pr eps x p Q_[p] y` (`Defs:41`: a marked map from $\pi_1^{\mathrm{et}}(\mathbb{P}^1_{\mathbb{Q}_p} \setminus \{y_0, \dots, y_{m+1}, \infty\})$ into $E$ whose root-of-unity orientation $\varepsilon'$ satisfies $\varepsilon'_M = \varepsilon_M$ for $M = p - 1$ and $M = p^a$).
  - `ExactPointFromLevels` (`:17`): if $y : \mathrm{Fin}(m + 2) \to K$ satisfies `IsMarkedLineOverExtension` at a norm-$p$ place $(v, K, w)$ and $z : \mathrm{Fin}(m + 2) \to k$ ($z_0 = 0$) realizes the unit difference classes $d_{i, j}$ (`z_j - z_i = u`), then every normalized cross-ratio `uu y 0 j = (y_j - y_0)/(y_1 - y_0)` equals `algebraMap k K (z j)`.
  - `Gen l chi q sigma` (`:97`) and `DecompositionElementsDense l` (`:101`): `Gen l chi q sigma` states that $\overline{\langle \chi(\sigma) \rangle} \le \mathbb{Z}_l^\times$ contains every unit $h \in \mathbb{Z}_l^\times$ congruent to $1$ modulo the exact $l$-power dividing $q - 1$; `DecompositionElementsDense l` asserts that an open normal subgroup $G' \trianglelefteq_o G_k$ is covered (`Cov l`) by procyclic decomposition subgroups $\langle \sigma \rangle \le D_v$ ($v \in P$) with non-torsion $\chi_l(\sigma)$ satisfying `Gen l (chi l k) N(v) sigma`.
  - `GluingLocalExponents` (`:25`) and `DensityOneProLTheorem` (`:36`): glue local marked realizations across a Dirichlet-density-$1$ set $P$ (needing only $\varepsilon'_{N(v)-1} = \varepsilon_{N(v)-1}$ and $\mathrm{uu}(y, 0, j) = z_j$!) into `IsLineGroupMarkedAtInfinity l pr eps x z iota` for every prime $l$.

---

## 3. The main theorems

- **Theorem 3.1 (Local $\mathbb{Q}_p$ punctured-line realization via pole-free weight-$1$ eigenforms --- `weightOneForms_holds`, `densityOnePlaces_TB_holds`, and `localStepAtPlace_holds`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Theorems:21, 22, 24`).**
  For every prime $p$:
  1. (`weightOneForms_holds`, `:21`, and `densityOnePlaces_TB_holds`, `:22`): `Forms_Cut p` and `EigenformsInRestrictionField p` hold --- for $p \ne 2$, every weight-$1$ continuous additive map $w$ vanishing on cusps produces a pole-free nonzero rational/algebraic eigenfunction $g_0 \in KK^\times$ transforming by the root-of-unity character $\iota(\varepsilon_M)^{l(f)}$.
  2. (`localStepAtPlace_holds`, `:24`): `LocalStepStatement p` holds unconditionally.

- **Theorem 3.2 (Exact $k$-rational cross-ratio locking from $(p - 1)$- and $p^a$-levels --- `exactPointFromLevels_holds`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Theorems:16`).**
  `ExactPointFromLevels` holds unconditionally.

- **Theorem 3.3 (Frobenius congruence-unit density, local-exponent gluing, and global pro-$l$ punctured-line recognition for all primes $l$ --- `decompositionElementsDense_holds`, `gluingLocalExponents_holds`, and `densityOneProLTheorem_holds`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Theorems:26, 30, 31`).**
  `DecompositionElementsDense l` (for all primes $l$), `GluingLocalExponents`, and `DensityOneProLTheorem` hold unconditionally.

---

## 4. The proofs, worked through

### 4.1 Local $\mathbb{Q}_p$-realization and root-of-unity pinning (`Theorems.lean:15`--`25`)

At an admissible odd degree-one place $v \mid p$ ($p \ne 2$, $k_v = \mathbb{Q}_p$):
1. `proLQuotientsDensityOne_Gm` (`MarkedRestriction/Main:70`) verifies that the fiber product `Gam pr p iota` is closed with surjective projection `prT`, genus-$0$ surface relation `PreAll`, and $p$-adic cyclotomic cusp marking `MkAll`.
2. Combining `CofinalWeightConditions` with the profinite local punctured-curve theorem (`ProfiniteSurfaceGroupLocal.localTheoremAlgebraicForm_holds p`) and genus-$0$ quotient descent (`proLQuotientsDensityOne_Q` at `RestrictionField/Main:13`) reconstructs a Galois function-field tower $KK / \overline{\mathbb{Q}}_p(t)$ over a $\mathbb{Q}_p$-punctured line $y : \mathrm{Fin}(m + 2) \to \mathbb{Q}_p$.
3. On each mod-$M$ abelian cover (`M = p - 1` or `M = p^a`), `ThreeCuspCharactersOccur` hands a weight-$1$ additive $\mathbb{C}_p$-map $w$, which `SectionWeightOneForms.weightOneForms_without_poles` (`WeightOneForms/Main`) integrates/descends via Sen/Hodge--Tate weight-$1$ logarithmic forms into a pole-free Kummer eigenfunction $g_0 \in KK^\times$ (`densityOnePlaces_TB_holds`), forcing the local root-of-unity orientation $\varepsilon'$ to agree with $\varepsilon$ at every cyclotomic level $M = p - 1$ and $M = p^a$ (`uniformRootsOfUnitySystem_holds`, `RootsOfUnitySystem/Main:68`)!

### 4.2 Coprime Bezout + Fermat-congruence proof of `exactPointFromLevels_holds` (`LocalToGlobal/CoprimeLevels.lean:12`--`98`)

Fix $j \ne 0$ and let $\eta := \mathrm{uu}(y, 0, j) \cdot u^{-1} \in K^\times$, where $u = z_j - z_0 = z_j \in k^\times$. We want to prove $\eta = 1$:
1. **Level-$M$ power extraction (`key` at `:87`--`90`):** Because $\varepsilon'_M = \varepsilon_M$ for every `IsCyclotomicLevel p M`, level-$M$ Kummer comparison between the local line coordinates $y$ and the global unit difference class $d_{0, j}$ (`pt_ratio` at `:88`) shows that $\eta \in (K^\times)^M$ for $M = p - 1$ and for $M = p^a$ ($a \in \mathbb{N}$)!
2. **Bezout combination (`bezout_exists_eq_pow_mul_of_coprime` at `:12`--`21`):** Since $\gcd(p - 1, p^a) = 1$, writing $1 = A(p - 1) + B p^a$ in $\mathbb{Z}$ from $\eta = s^{p-1} = r_a^{p^a}$ gives $\eta = (r_a^A s^B)^{(p - 1) p^a}$ for **every** $a \in \mathbb{N}$!
3. **Valuation + Fermat residue kill-shot (`ex_one` at `:23`--`67`):** Let $q = N(v) = p \ge 2$. Since $(q - 1) q^a \mid \operatorname{ord}_w(\eta) \in \mathbb{Z}$ for $a = |\operatorname{ord}_w(\eta)|$ and $(q - 1) q^a > a$, $\operatorname{ord}_w(\eta) = 0$, and hence $\operatorname{ord}_w(z_a) = 0$ for every $(q - 1) q^a$-th root $z_a$ of $\eta$ (`hroot` at `:35`--`43`). Set $s_a := z_a^{q - 1} \in \mathcal{O}_w^\times$. By Fermat's little theorem in the finite residue field $\kappa(w)$ of order $q$, $w(s_a - 1) < 1$, i.e., $w(s_a - 1) \le \exp(-1)$ (`fermat_valuation_pow_sub_one_lt_one` at `:48`)! Raising $s_a$ repeatedly to the $q$-th power improves the congruence by at least one uniformizer power at each step (`valuation_pow_absNorm_sub_one_le` at `:56`), giving
   $$w(\eta - 1) \;=\; w\bigl(s_a^{q^a} - 1\bigr) \;\le\; \exp\bigl(-(a + 1)\bigr) \qquad \forall a \in \mathbb{N}!$$
   Since $w$ is discrete/Archimedean-valued in $\mathbb{Z} \cup \{-\infty\}$, $\eta - 1 = 0$, so $\mathrm{uu}(y, 0, j) = z_j$!

### 4.3 Frobenius principal-unit closure and cross-prime pro-$l$ gluing (`FrobeniusDensity/Main.lean:24`--`104`, `Gluing/Main.lean:9`--`126`)

Now fix **any** prime $l$ (including $l = 2$!). How do we glue the pro-$l$ quotients of our local marked maps across $v \in P$ when at each $v \in P$ ($q = N(v)$), $\varepsilon'$ only matches $\varepsilon$ at $M = q - 1$?
1. **Quantifying the local $l$-adic unit discrepancy (`tw_rel` and `tw_one` at `Gluing/Main:43, 62`):** Comparing the two primitive root-of-unity systems $\iota'(\varepsilon)$ and $\iota'(\varepsilon')$ yields a unique unit $h_v \in \mathbb{Z}_l^\times$ scaling all pro-$l$ cuspidal inertia generators (`IsPadicPower₂` on $(l, z'_c, h_v, u)$ at `:47`--`56`); because $\varepsilon'_{q-1} = \varepsilon_{q-1}$, whenever $l^a \mid (q - 1)$ we have **$h_v \equiv 1 \pmod{l^a}$** (`tw_one`)!
2. **Producing Frobenius elements whose $\chi_l$-powers generate $1 + l^a \mathbb{Z}_l$ (`dn_form` and `dn_main` at `FrobeniusDensity/Main:24`--`104`):** Restrict to the open normal subgroup $G' := \mathrm{fx}(k, l^2) = \mathrm{Gal}(\overline{k} / k(\mu_{l^2})) \trianglelefteq_o G_k$ (`:12, 51`). To approximate any $\gamma \in G'$ inside any open normal neighborhood $U = E.\mathrm{fixingSubgroup}$, adjoin $\zeta_{l^2}$ to $E$ ($L := E \cdot k(\zeta_{l^2})$ at `:58`) and invoke Dirichlet density $1$ of $P$ + cyclic Chebotarev density (`dn_fin` + `frobeniusTheoremCyclic_holds` at `:64`), obtaining a place $v \in P$ with $l \nmid q = N(v)$. Factor $q - 1 = l^a m$ with $l \nmid m$ (`:73`), and lift Frobenius to a decomposition element $\delta \in D_v$ acting on $\mu_{l^{a+3}}$ by $q$-th powers (`dn_lift` at `:74`) whose conjugate $t \delta^n t^{-1}$ agrees with $\gamma$ on $E$. Because $\delta \in \mathrm{fx}(k, l^2)$ fixes $\mu_{l^2}$, `dn_form` (`:24`--`46`) proves $a \ge 2$ (`a = b + 2`) and
   $$\chi_l(\delta) \;=\; 1 + l^{b+2} c \qquad \text{with } c \in \mathbb{Z}_l^\times!$$
   Because $b + 2 \ge 2$ (which handles **$l = 2$** where $1 + 4 \mathbb{Z}_2$ is procyclic, as well as all odd $l$ where $1 + l \mathbb{Z}_l$ is procyclic!), `dn_gen` (`PrincipalUnitClosure:46`) proves $\overline{\langle \chi_l(\delta) \rangle} = 1 + l^a \mathbb{Z}_l$!
3. **Twisting away $h_v$ and global gluing (`Gluing/Main:60`--`126`):** Since $h_v \in 1 + l^a \mathbb{Z}_l = \overline{\langle \chi_l(\delta) \rangle}$, `tw_ex` (`Twist/Main:41`) twists the $h_v$-scaled local isomorphism $\theta$ by a limit of $\delta$-conjugations in $E'$ to obtain an **untwisted ($h = 1$) marked isomorphism $\theta'$ over $\langle \delta \rangle$** (`:60`), simultaneously matching the cusp at infinity (`conj_generatorAtInfinity_cyclotomic_pow_geometric` at `:70`). Finally, since the conjugates of $\langle \delta \rangle$ cover $G' = \mathrm{fx}(k, l^2)$ densely (`hcov` at `:88`), free-pro-$l$ centralizer gluing (`exists_markedIso_extending` at `:92`) extends the local isomorphisms uniquely to all of $G_k$!

---

## 5. What we learn

- **Why restricting to $\mathrm{Gal}(\overline{k} / k(\mu_{l^2}))$ unlocks $l = 2$ (`FrobeniusDensity/Main.lean:24`--`51`):** For $l = 2$, $1 + 2 \mathbb{Z}_2 = \{\pm 1\} \times (1 + 4 \mathbb{Z}_2)$ is *not* procyclic, so a generic odd prime $q \equiv 3 \pmod 4$ can have $\chi_2(\mathrm{Frob}_v) = -1 + 4 c$, failing to generate all $\equiv 1 \pmod 2$ units! Passing simply to the open normal subgroup `fx k (l^2)` fixing $\mu_{l^2}$ forces $q \equiv 1 \pmod{l^2}$ ($a = b + 2 \ge 2$) so $\chi_l(\delta) = 1 + l^{b+2} c$ lies inside the procyclic $l$-adic exponential subgroup $1 + l^2 \mathbb{Z}_l$ uniformly for **$l = 2$ and every odd $l$**!
- **Two coprime cyclotomic levels $(p - 1, p^\infty)$ pin local points to global coordinates (`CoprimeLevels.lean:12`--`67`):** Combining tame roots of unity ($\mu_{p-1} \subset \mathbb{Q}_p^\times$) with wild $p$-power Kummer towers eliminates $\eta = \mathrm{uu}(y, 0, j)/z_j$ by Fermat residue congruence + $p$-power Binomial lifting without needing auxiliary prime-to-$p$ extensions.

---

## 6. Human sources

- Jean-Pierre Serre, *Abelian $l$-Adic Representations and Elliptic Curves*, W. A. Benjamin, New York, 1968; rev. reprint A K Peters, 1998 (Dirichlet/Chebotarev Frobenius density and $l$-adic cyclotomic principal-unit subgroups $1 + l^a \mathbb{Z}_l$).
- Hiroaki Nakamura, *Galois rigidity of pure sphere braid groups and profinite calculus*, J. Math. Sci. Univ. Tokyo **1** (1994), 71--136 (pro-$l$ genus-zero Galois rigidity, cyclotomic inertia orientation, and cross-ratio recovery on $\mathbb{P}^1 \setminus D$ for $|D| \ge 4$).
- Shinichi Mochizuki, *The Local Pro-$p$ Anabelian Geometry of Curves*, Invent. Math. **138** (1999), 319--423 (local $p$-adic Hodge--Tate curve recognition).
- *Unfound constructions after literature search:* The cross-prime local-to-global gluing `densityOneProLTheorem_holds` (reconstructing global pro-$l$ punctured-line extensions for all $l$, including $l = 2$, from odd-$p$ degree-one local Hodge--Tate + weight-$1$ three-cusp eigenform realizations via `fx k (l^2)` principal-unit closure and `(p - 1) p^a` Bezout-Fermat cross-ratio locking): none found (searched: `"density one" "degree one places" "pro-l" "punctured line" "Hodge-Tate"`, `"weight 1" "three-cusp" "local-to-global" "pro-l" "anabelian"`).

---
