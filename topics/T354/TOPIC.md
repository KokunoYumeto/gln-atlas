# T354: `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing`

*Written by `Gemini 4 Carbon at high effort` (`w01`, Phase 2 proof walkthrough).*

## 1. What the topic builds and why

`AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing` (`70` files, `5,321` lines) proves the local-to-global Hasse-principle gluing theorems for number-field Galois extensions of punctured genus-$0$ pro-$\ell$ line groups (`proLLineOfDensityOne_holds`, `globalLineOfDensityOne_holds`, and `globalLineOfDensityOneAllMarks_holds`). Starting from an abstract compact group extension $1 \to \ker(\mathrm{pr}) \to E \xrightarrow{\mathrm{pr}} G_k \to 1$ over a number field $k$ with $m + 3$ marked cuspidal elements $x_0, \dots, x_{m+2}$ whose $v$-adic restrictions across a **Dirichlet-density-$1$** set of primes $P$ of $k$ match punctured $k_v$-lines, `T354` glues those local $v$-adic identifications into a single injective global $k$-rational configuration $p_0 = 0,\, p_1 = 1,\, p_2, \dots, p_{m+1} \in k$ with $S$-unit differences $p_j - p_i \in k^\times$ and establishes canonical pro-$\ell$ arithmetic fundamental group isomorphisms $E / \mathrm{ProLResidual}(\ell, \ker \mathrm{pr}) \simeq \pi_1^{\mathrm{et}, (\ell)}(\mathbb{P}^1_k \setminus \{p_0, \dots, p_{m+1}, \infty\})$ for **every** prime $\ell$.

Within `out/MAP.md` (`MAP_1.md`, `AnabelianGeometry` group), `T354` is the global genus-$0$ coordinate-reconstruction and outer-action Hasse-gluing hub of `AbsoluteGrothendieckConjecture`:
- Upstream, it imports `T306` (`MarkedLineExtensions`, supplying local density-one cross-ratio integrality `DensityOneLinesFirstHalf` and immediate completion embeddings) and `DegreeOnePrimeRigidity` (cyclic Frobenius density `frobeniusTheoremCyclic_holds`).
- Downstream, `T354` feeds the configuration-space / higher-genus reduction and curve-isomorphism assembly (`T411` `CurveGroupIsomorphisms` and `T021` `Results`), directly supporting `Results.absolute_grothendieck_conjecture`.

---

## 2. The definitions

- **`IsCuspScalingOuterAction`, `Cnj`, and `Cov`** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Defs:20`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Defs:26`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Defs:28`):
  For a prime $\ell$, topological group $G$, character $\chi : G \to \mathbb{Z}_\ell^\times$, pro-$\ell$ group $F$, and marked elements $x : \mathrm{Fin}\,n \to F$:
  - `IsCuspScalingOuterAction l chi x rho` requires $\rho : G \to \mathrm{MulAut}(F)$ to act by continuous automorphisms, satisfy $\rho_\sigma \circ \rho_\tau = \mathrm{Ad}_u \circ \rho_{\sigma\tau}$ ($u \in F$), be continuous modulo every open normal subgroup $N \trianglelefteq F$ up to inner automorphisms, and scale every cusp $x_c$ up to $F$-conjugacy to the $\ell$-adic power $x_c^{\chi(\sigma)}$ (`IsPadicPower_2`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Defs:12`).
  - `Cnj D a rho rho'` states that $a \in \mathrm{MulAut}(F)$ intertwines $\rho|_D$ and $\rho'|_D$ up to inner automorphisms of $F$.
  - `Cov l chi G' D` requires $G' \trianglelefteq G$ to lie in the closure of $\bigcup_{D \in \mathcal{D},\, \tau \in G} \tau D \tau^{-1}$ and every subgroup $D \in \mathcal{D}$ to contain an element $\sigma \in D \cap G'$ such that $\chi(\sigma) \in \mathbb{Z}_\ell^\times$ has **infinite order**.
  *Comparison with classical notion:* New group-theoretic abstraction of the Chebotarev density + Frobenius non-torsion cyclotomic weight condition satisfied by a Dirichlet-density-$1$ set of decomposition groups $D_v \le G_k$ ($v \nmid \ell$).

- **`ScalarAutGroup`, `wS`, and `Filt`** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Defs:42`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Defs:56`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Defs:35`):
  - `ScalarAutGroup l F` is the subgroup of pairs $(f, u) \in \mathrm{MulAut}(F) \times \mathbb{Z}_\ell^\times$ where $f$ is continuous and multiplies every continuous homomorphism $\lambda : F \to \mathbb{Z}_\ell$ by $u$ (`ActsByScalarOnHoms`, `Defs:18`), with weight projection `wS l F : ScalarAutGroup l F ->* Z_l^x`.
  - `Filt l w J I phi` axiomatizes a separated descending normal filtration $J_1 = \ker(w) \trianglerighteq J_2 \trianglerighteq \dots$ ($\bigcap_{m \ge 1} J_m = \{1\}$) whose graded quotients $J_m / J_{m+1}$ are embedded into $\mathbb{Z}_\ell^{I(m)}$ by homomorphisms $\varphi_{m, i} : J_m \to \mathbb{Z}_\ell$ obeying the homogenous weight-$m$ conjugation law
    $$\varphi_{m, i}(\beta a \beta^{-1}) \;=\; w(\beta)^m \cdot \varphi_{m, i}(a) \qquad (\forall \beta \in A,\; a \in J_m).$$
  *Comparison with classical notion:* Variant of the Ihara / Johnson-Jennings-Zassenhaus weight filtration on $\mathrm{Aut}(F)$ for a free pro-$\ell$ group $F$, restricted to scalar-abelianization automorphisms and constructed via iterated right differences of $\mathbb{Z}_\ell$-valued polynomial functions on $F$ (`Pol l (m + 2)`).

- **`IsProLLineGroup`, `ProLLineOfDensityOne`, and `GlobalLineOfDensityOne`** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Defs:104`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Statement:59`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Statement:70`):
  `IsProLLineGroup l pr epsilon x p iota` identifies $E / \mathrm{ProLResidual}(\ell, \ker \mathrm{pr})$ via a continuous surjection $\pi : \mathrm{Aut}_{k(X)}(\Omega) \to E / \mathrm{ProLResidual}(\ell, \ker \mathrm{pr})$ whose kernel is exact pro-$\ell$ ramification outside $\{p_0, \dots, p_{m+1}, \infty\}$ (`InL`, `Defs:98`) and which sends $\varepsilon$-canonical inertia generators `Can` (`Defs:93`) over each $p_c$ onto the $\ker(\mathrm{pr})$-conjugacy class of $x_c$. `GlobalLineOfDensityOne` asserts that from density-$1$ $v$-adic line realizations `Full` and class-group unit data `Dcl`, one recovers global distinct points $p_0 = 0,\, p_1 = 1,\, p_2, \dots, p_{m+1} \in k$ with $p_j - p_i \in k^\times$ and `IsProLLineGroup` for *all* primes $\ell$.

---

## 3. The main theorems

1. **Separated Homogeneous Weight Filtration on `ScalarAutGroup` (`scalarAutFiltration_holds`)** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Main:35`, proved via `scalarAutFiltration_of_separation` at `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.AutomorphismFiltration.Main:6`):
   For every prime $\ell$ and free pro-$\ell$ group $(F, b)$ of rank $r$, `ScalarAutGroup l F` admits a continuous separated weight filtration `Filt l (wS l F) J I phi`.

2. **Local-to-Global Rigidity for Outer Actions on Free Pro-$\ell$ Groups (`freeGroupLocalToGlobal_holds`, `genusZeroProLTheorem_holds`, `genusZeroGluingMarkedExtension_holds`)** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Main:36`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Main:37`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Main:38`; proved in `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.FreeGroupOuterActions:24`):
   If $\rho, \rho' : G \to \mathrm{MulAut}(F)$ are $\chi$-cusp-scaling outer actions on a free pro-$\ell$ group $F$ of rank $r + 2 \ge 2$ (or a genus-$0$ marked surface group with $n \ge 3$ cusps) and $\mathcal{D}$ satisfies `Cov l chi G' D` such that $\rho|_D$ and $\rho'|_D$ are cusp-preservingly outer-conjugate for every $D \in \mathcal{D}$, then **any single** cusp-preserving local conjugator $a \in \mathtt{A1}(b)$ on one $D_0 \in \mathcal{D}$ already conjugates $\rho$ to $\rho'$ on **all of $G$**, and is unique up to inner automorphisms of $F$!

3. **Dirichlet-Density-$1$ Decomposition Coverage and Global Punctured-Line Reconstruction (`decompositionGroupsDensityOne_holds`, `proLLineOfDensityOne_holds`, `globalLineOfDensityOne_holds`, `globalLineOfDensityOneAllMarks_holds`)** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Main:39`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Main:46`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Main:49`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Main:50`; proved in `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.Gluing:8`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.Gluing:64`):
   $$\mathtt{DecompositionGroupsDensityOne}(\ell), \qquad \mathtt{ProLLineOfDensityOne}, \qquad \mathtt{GlobalLineOfDensityOne}, \qquad \mathtt{GlobalLineOfDensityOneAllMarks}.$$

---

## 4. The proofs, worked through

### Proof 1: Weight-Filtration Local-to-Global Outer Action Gluing (`AutomorphismFiltration.Main` and `FreeGroupOuterActions`)

*Conceptual idea.* Suppose two Galois outer actions $\rho, \rho' : G_k \to \mathrm{Out}(F)$ on the free pro-$\ell$ group $F = \pi_1^{(\ell)}(\mathbb{P}^1_{\bar{k}} \setminus \{p_0, \dots, p_{m+1}, \infty\})$ become conjugate over $D_v \le G_k$ for a density-$1$ set of primes $v$ by local cusp-preserving automorphisms $a_v$. A priori $a_v$ could vary wildly with $v$ (producing a non-trivial Tate-Shafarevich $H^1(G_k, \mathrm{Out}^*(F))$ class)!
`T354` proves that this Tate-Shafarevich obstruction **vanishes identically**:
1. Using Belyi-style cusp-normalised representatives (`Bel_Cut`: fixing the first cusp and a dual basis normalization modulo inner automorphisms, where centralizers are trivial), $\rho$ and $\rho'$ lift canonically from outer actions to **honest homomorphisms** $\rho_1, \rho_2 : G \to \mathtt{ScalarAutGroup}(\ell, F)$, and each local conjugator $a_D$ lifts to a weight-$1$ element $q_D \in J_1 = \ker(w_S)$ satisfying $\rho_1(\sigma) q_D = q_D \rho_2(\sigma)$ on $D$.
2. Fix $D_0 \in \mathcal{D}$ with conjugator $q = q_{D_0}$. For any other $D' \in \mathcal{D}$, $u = q_{D'} q^{-1} \in J_1$ commutes with $\rho_1(\sigma)$ for $\sigma \in D'$? Wait: $\rho_1(\sigma) q_{D'} = q_{D'} \rho_2(\sigma)$, while modulo $J_m$ (inductively assuming $\rho_1 \equiv \mathrm{Ad}_q \circ \rho_2 \pmod{J_m}$ on all of $G$), $u$ commutes modulo $J_{m+1}$ with $\rho_1(\sigma)$ for $\sigma \in D' \cap G'$!
3. On $J_m / J_{m+1}$, conjugation by $\rho_1(\sigma)$ scales $\varphi_{m, i}$ by $\chi(\sigma)^m$! Choosing $\sigma \in D' \cap G'$ with $\chi(\sigma)$ of infinite order (`Cov`), $\chi(\sigma)^m - 1 \ne 0$ in the domain $\mathbb{Z}_\ell$, forcing $q_{D'} \equiv q \pmod{J_{m+1}}$ on *every* $D' \in \mathcal{D}$, hence $\rho_1 \equiv \mathrm{Ad}_q \circ \rho_2 \pmod{J_{m+1}}$ on every conjugate $\tau D' \tau^{-1}$, and by continuity + density (`Cov`) on all of $G'$ (and $G$)! Since $\bigcap_{m \ge 1} J_m = \{1\}$, $\rho_1 = \mathrm{Ad}_q \circ \rho_2$ globally!

*Step-by-step derivation:*
1. **Polynomial-difference filtration on `ScalarAutGroup` (`AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.AutomorphismFiltration.Main:6-65`):** Define $J_m = \mathtt{polyFixingSubgroup}(\ell, F, m)$ consisting of $(f, 1) \in \mathtt{ScalarAutGroup}(\ell, F)$ fixing all $\mathbb{Z}_\ell$-polynomial functions $g \in \mathtt{Pol}(\ell, m+1)$ on $F$, with $I(m) = \mathtt{Pol}(\ell, m+2) \times F$ and $\varphi_{m, (g, y)}(a) = g(a(y)) - g(y)$.
   - $J_1 = \ker(w_S)$ because degree-$2$ polynomial functions have degree-$1$ right differences (`isHom_sub_of_pol_two`, `lines 11-20`).
   - Separation $\bigcap_{m \ge 1} J_m = \{1\}$ (`lines 22-37`): if $a(y) y^{-1} \ne 1$, polynomial separation of free pro-$\ell$ groups `hsep` (`free_pro_l_separation`) finds $g \in \mathtt{Pol}(\ell, m+1)$ with $g(a(y) y^{-1}) \ne g(1)$, so right-translating $z \mapsto g(z y^{-1}) \in \mathtt{Pol}(\ell, m+2)$ detects $a \notin J_{m+1}$.
   - Additivity and weight-$m$ scaling (`lines 45-61`): for $a \in J_m$ and $g \in \mathtt{Pol}(\ell, m+2)$, $y \mapsto g(a(y)) - g(y)$ has degree $\le m+1$ (`hom_pol`), so $a' \in J_m$ fixes it (`line 49`), giving $\varphi_m(a a') = \varphi_m(a) + \varphi_m(a')$; and `pol_comp_sub_pow_smul` shows $g \circ \beta - w(\beta)^{m+1} g$ has degree $\le m+1$, yielding $\varphi_m(\beta a \beta^{-1}) = w(\beta)^m \varphi_m(a)$ (`line 59`).
2. **Rigidifying outer actions and inducting down $J_m$ (`AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.FreeGroupOuterActions:24-103`):** `Bel_Cut` (`hBel`) selects a normalized subgroup $B \le \mathtt{ScalarAutGroup}(\ell, F)$ containing a unique inner-class representative (`uq`, `line 30`) for every cusp-scaling automorphism (`r + 2 >= 2` cusps). `lift` (`lines 35-44`) lifts $\rho, \rho'$ to continuous homomorphisms $\rho_1, \rho_2 : G \to B$, and `la` (`lines 47-58`) lifts any local conjugator $(D, a)$ to $q \in B \cap \ker(w_S)$ commuting with $(\rho_1, \rho_2)$ on $D$. Feeding `(J, I, phi)` into `co_core` (`hC1`, `hC2`, `line 29`) executes the weight-$m$ non-zero-divisor induction across `Cov l chi G' D` (`lines 62-84`), proving $\rho_1 = \mathrm{Ad}_q \circ \rho_2$ on all of $G$, while `hC1` (`lines 92-101`) uses $\chi(s)$ of infinite order on $D$ to prove $q' q^{-1} = 1$ for any second conjugator $a'$. `co_n` (`lines 111-122`) specializes this to genus-$0$ marked surface groups ($n = r + 3$ cusps, free of rank $r + 2$ by `Fr_Cut`).

---

### Proof 2: Gluing Punctured Lines over Number Fields from Density-$1$ Primes (`MarkedExtensions.Gluing`)

*Step-by-step derivation (`AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.Gluing:8-70` and `GenusZeroGluing.Main:39-54`):*
1. **Density-$1$ decomposition groups satisfy `Cov` (`GenusZeroGluing.Main:39`):** `decompositionGroupsDensityOne_holds` combines `frobeniusTheoremCyclic_holds` (`T306` / `DegreeOnePrimeRigidity`, showing conjugates of $D_v$ for $v \in P \setminus \{v \mid \ell\}$ are dense in $G_k$ when $\mathrm{dens}(P) = 1$) with `co_inf` (Frobenius at $v \nmid \ell$ has norm $q_v \in \mathbb{Z}_\ell^\times$ of infinite multiplicative order!) to discharge `Cov l (chi l k) top {D_v}`.
2. **Global pro-$\ell$ line isomorphism (`co_gl`, `Gluing:8-62`):** Given $p : \mathrm{Fin}(m+2) \to k$ matching the normalized local cross-ratios $\mathrm{uu}(y_v, 0, j) = (y_{v, j} - y_{v, 0}) / (y_{v, 1} - y_{v, 0})$ on $P \ne \emptyset$, $p$ is automatically injective (`hp`, `lines 11-17`). `hQuo` extracts the maximal pro-$\ell$ fiber quotient $E_1 = E / \mathrm{ProLResidual}(\ell, \ker \mathrm{pr})$, while `hEx` constructs the model geometric pro-$\ell$ line extension $E'$ of $\mathbb{P}^1_k \setminus \{p_0, \dots, p_{m+1}, \infty\}$. At each $v \in P$, `ConstantExtensionAffine` (`hBC`) and `Loc_Cut` (`hLoc`, using Hopfianness of free pro-$\ell$ groups `hopfian_holds`) produce a local marked isomorphism $\theta_v : \ker(\mathrm{pr}') \simeq \ker(\mathrm{pr}_1)$ over $D_v$ (`lines 20-38`). `AuxiliaryStatement` (`hNE`, proved from `freeGroupLocalToGlobal_holds` and triviality of centralizers `centralisers_holds`) glues the local $\theta_v$ into a global marked extension isomorphism $\Phi : E' \simeq E_1$ (`line 41`), establishing `IsProLLineGroup` for every prime $\ell$.
3. **Recovering the $k$-rational coordinates $p_j$ (`co_dn`, `Gluing:64-69`):** `DensityOneLinesFirstHalf` (`T306`) reconstructs $p_0 = 0, p_1 = 1, p_2, \dots, p_{m+1} \in k$ with $S$-unit differences $p_j - p_i$ from the local cross-ratios and class-group data `Dcl`, and feeds $p$ into `co_gl` (`ProLLineOfDensityOne`) to prove `GlobalLineOfDensityOne`.

---

## 5. What we learn

1. **Strict local-to-global Hasse rigidity (`H^1_{\mathrm{loc}=0} = 0`) for cyclotomic-scaling outer Galois actions on free pro-$\ell$ groups:** A single local cusp-preserving conjugator at *one* prime $v_0 \nmid \ell$ automatically extends to a global $G_k$-conjugator once local conjugators exist (even without compatibility between primes!) across a set of primes whose Frobenii are dense in $G_k$ (`FreeGroupLocalToGlobal`, `Statement:18`). The mechanism is purely graded-linear: on each polynomial-difference graded piece $J_m / J_{m+1}$ of `ScalarAutGroup`, Frobenius acts by $q_v^m \ne 1$, killing every local ambiguity before it can create a global $1$-cocycle!
2. **Polynomial-function right differences build the weight filtration without Lie algebras:** Instead of passing through Malcev $\mathbb{Q}_\ell$-completions or Baker-Campbell-Hausdorff series (which introduce denominators $\ell!$ for small $\ell$, including $\ell = 2$), `AutomorphismFiltration.Main:6` defines $J_m$ integrally over $\mathbb{Z}_\ell$ for *all* primes $\ell$ (including $\ell = 2$) via right-difference degree $\mathtt{Pol}(\ell, m+1)$.

---

## 6. Human sources

- Y. Ihara, *Profinite braid groups, Galois representations and complex multiplications*, Annals of Mathematics (2) 123 (1986), no. 1, pp. 43-106.
- H. Nakamura, *Galois rigidity of pure sphere braid groups and profinite calculus*, Journal of Mathematical Sciences, University of Tokyo 1 (1994), no. 1, pp. 71-136.
- A. Tamagawa, *The Grothendieck conjecture for affine curves*, Compositio Mathematica 109 (1997), no. 2, pp. 135-194.
- S. Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138 (1999), no. 2, pp. 319-423.

*Notes on attribution and novelty:*
- Normalization of outer Galois actions on pro-$\ell$ fundamental groups of $\mathbb{P}^1 \setminus \{p_0, \dots, p_{m+1}, \infty\}$ via cuspidal inertia conjugacy classes and weight filtrations builds on Ihara's pro-$\ell$ braid/Belyi power-series filtration (Ihara 1986, Sections 1-2), Nakamura's Galois rigidity of sphere braid / punctured genus-$0$ groups (Nakamura 1994, Sections 1-3), and Tamagawa's affine-curve Grothendieck conjecture (Tamagawa 1997, Sections 2-5).
- For the abstract local-to-global Hasse gluing theorem `FreeGroupLocalToGlobal` across dense non-torsion-weight subgroup families `Cov` (`GenusZeroGluing.Statement`, line 18; `FreeGroupOuterActions`, line 24), the integral $\mathbb{Z}_\ell$-polynomial right-difference construction of `ScalarAutFiltration` valid for all primes $\ell$ including $\ell = 2$ (`AutomorphismFiltration.Main`, line 6), and the density-$1$ $v$-adic-to-global line assembly `GlobalLineOfDensityOne` (`GenusZeroGluing.Main`, line 49), no prior human publication with this exact formulation was found (`none found`; searched: `"ScalarAutGroup" polynomial right differences weight filtration free pro-l local to global`, `"Dirichlet density 1" local lines global punctured line anabelian gluing`).

---
