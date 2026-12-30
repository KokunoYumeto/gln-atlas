# T475: `AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters` --- Finite and Compact Group Virtual Character Theory, Frobenius Degree Divisibility, Completeness, Integer-Inner-Product Recognition, Norm-One Irreducibility, and Pro-$l$ Virtual-Section Criteria

*Walkthrough written by `Gemini 4 Carbon at high effort`.*

## 1. What the topic builds and why

`T475` (`AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters`, `22` files, `1,384` lines) develops **self-contained complex representation and virtual character theory for finite groups and arbitrary compact topological groups** from scratch over Mathlib's `Matrix (Fin d) (Fin d) C`, and formulates the four **pro-$l$ virtual-character homomorphism, transfer, and Heisenberg $2$-cocycle criteria ($l \ne 2$)** driving the virtual-section / class-map lifting machinery in `AbsoluteGrothendieckConjecture`.

Why does anabelian geometry (`Results.Main.section_conjecture_theorem`, via `T551`, `T556 VirtualSections`, `T580 ClassMaps`, and `T549 LegendreCurvesDensity`) need virtual characters on compact/profinite groups?
When constructing or lifting Galois sections via trace/Lefschetz data or class-function correspondences (`VirtualSections`, `ClassMaps`), one obtains functions $\theta : P \to \mathbb{C}$ on a profinite or pro-$l$ group $P$ that are *a priori* only **virtual characters** (`VCh theta`: differences $\theta_1 - \theta_2$ of traces of locally constant complex matrix representations) rather than group homomorphisms! To turn a virtual character $\theta$ back into a genuine group homomorphism $\kappa : P \to A$ or a Heisenberg $2$-cocycle trivialization $T(g h) = T(g) + T(h) + a(g) b(h)$:
1. One needs the complete finite- and compact-group toolkit (`Main.lean:10`--`28`): Schur's lemma (`schurLemmaMatrix_holds`), Maschke trace-splitting into irreducibles (`characterSumOfIrreducibles_holds`), character orthonormality (`irreducibleCharactersOrthonormal_holds`), Parseval norm decomposition $\sum_g |\theta(g)|^2 = |G| \sum_\xi m_\xi^2$ (`virtualCharacterConstituents_holds`), Frobenius's divisibility $d \mid |G|$ (`irreducibleDegreeDvdCard_holds`), completeness of irreducible characters on class functions (`irreducibleCharactersComplete_holds`), integer-inner-product recognition of virtual characters (`integralityCriterion_holds`), and **compact-group norm-$1$ irreducibility** (`normOneVirtualIrreducible_holds`, implying that a unit-modulus virtual character with $\theta(1) = 1$ is a genuine $1$-dimensional homomorphism $\theta : P \to \mathbb{C}^\times$, `unitVirtualCharacterIsHom_holds`)!
2. One needs the four pro-$l$ ($l \ne 2$) bridge statements (`Statement.lean:16`--`50`): `ProfiniteExponentialSumCharacter`, `ProfiniteHomFamilyLemma`, `ProfiniteTransferLemma`, and `ProfiniteOddPrimeCharacterStatement`.

On the global route map (`out/MAP.md` Trunk D and `out/map/MAP_1.md`), `T475` imports only `Mathlib` and `ForMathlib.Compatibility.MemLp`, and feeds `T551`, `T556 VirtualSections`, `T580 ClassMaps`, and `T549 LegendreCurvesDensity` (`[SC 3/4, RL 10/12, Forms 1/6, ProP 10/14, Tower 14/21]`) toward `Results.Main.section_conjecture_theorem`.

---

## 2. The definitions

We inspect the exact Lean definitions in `CharacterDefs.lean`, `ClassFunctions/Statement.lean`, and `Statement.lean`, flagging the exact proof/specification boundary between `Main.lean` and `Statement.lean`.

- **`AbsoluteGrothendieck.VirtualCharacterLemmas.IsMatrixRepCharacter`, `IsVirtualCharacter`, `Irred`, `Irr`, and `ip`** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.CharacterDefs:7, 9, 11, 13, 15`):
  - `IsMatrixRepCharacter theta` (`:7`): $\exists d \in \mathbb{N},\; \rho : G \to_* M_d(\mathbb{C})$ such that $\theta(g) = \operatorname{tr}(\rho(g))$ for all $g \in G$; `IsVirtualCharacter theta` (`:9`): $\theta = \theta_1 - \theta_2$ for matrix representation characters $\theta_1, \theta_2$.
  - `Irred rho` (`:11`): $d > 0$ and the only $\rho(G)$-invariant $\mathbb{C}$-submodules $W \le \mathbb{C}^d$ are $\{0\}$ and $\mathbb{C}^d$; `Irr xi` (`:13`): $\xi = \operatorname{tr} \circ \rho$ for some irreducible $\rho$.
  - `ip theta eta` (`:15`): standard Hermitian inner product $|G|^{-1} \sum_{g \in G} \theta(g) \overline{\eta(g)}$ on finite-group functions. Comparison: *same* as classical complex character theory (note $d = 0$ gives the zero character `isMatrixRepCharacter_zero` at `BesselInequality:54`, while `Irred` explicitly requires $0 < d$).

- **`AbsoluteGrothendieck.VirtualCharacterLemmas.IsOpenKernelCharacter` and `VCh`** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Statement:5, 7`):
  - On any topological group $H$, `IsOpenKernelCharacter theta` (`:5`) requires $\theta = \operatorname{tr} \circ \rho$ for a **locally constant** homomorphism $\rho : H \to_* M_d(\mathbb{C})$ (`IsLocallyConstant rho`, which on a compact group is equivalent to continuity into discrete $M_d(\mathbb{C})$, i.e., open kernel!), and `VCh theta` (`:7`) defines compact/profinite virtual characters $\theta = \theta_1 - \theta_2$.
  - *Comparison & precision flag 1:* Notice `IsLocallyConstant rho` rather than `Continuous rho` for the usual Euclidean topology on $M_d(\mathbb{C})$! By the no-small-subgroups theorem (or totally disconnected profinite topology), every continuous complex finite-dimensional representation of a **profinite** group actually has open kernel (is locally constant); on an arbitrary compact connected Lie group like $U(1)$, `VCh` restricts specifically to finite-quotient (Artin-type) virtual characters!

- **Declaration-boundary precision flag 2 on `ProfiniteExponentialSumCharacter`, `ProfiniteHomFamilyLemma`, `ProfiniteTransferLemma`, and `ProfiniteOddPrimeCharacterStatement`** (`AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Statement:16, 20, 29, 41`):
  - Inside `T475`, all 19 general finite- and compact-group character theorems are **proved unconditionally** in `Main.lean:10`--`28` (and `CompactGroups/VirtualCharacters.lean:81` also proves `profiniteExponentialSumCharacter_of_finite` reducing the profinite exponential-sum character theorem to finite $l$-groups). Meanwhile, `Statement.lean` *declares* the four `: Prop` specifications for pro-$l$ groups $P$ (`Pro l P` at `:11`, $l \ne 2$):
    1. `ProfiniteExponentialSumCharacter l` (`:16`): for $n^4 < l$ and $\theta \in \mathrm{VCh}(P)$ matching $\sum_{i=1}^n \zeta_l^{j x_i}$ on powers $g^j$ of each element $g$, $\theta(g) = \sum_{i=1}^n \zeta_l^{\lambda_i(g)}$ for $n$ locally constant additive homomorphisms $\lambda_i : P \to \mathbb{Z}/l\mathbb{Z}$;
    2. `ProfiniteHomFamilyLemma l` (`:20`): for $|G|^4 < l$, $|G|!^2 < l$, and $2|G|^2 < l$, lifts a $G$-orbit map $c : P \to A$ ($A$ a finite $\mathbb{F}_l[G]$-module) whose linear dual sums $\sum_{\gamma \in G} \zeta_l^{b(\gamma \cdot c(g))}$ are virtual characters to a locally constant additive homomorphism $\kappa : P \to A$ unique up to $G$-action;
    3. `ProfiniteTransferLemma l` (`:29`): for $2|G| < l$ and a closed pro-$l$ Sylow-like subgroup $P \le H$ ($l \nmid [H : P N]$ for all open normal $N \trianglelefteq H$), extends $\kappa : P \to A$ to $\kappa' : H \to A$ along an injective-on-stabilizers $\mathbb{F}_l[G]$-quotient $\varphi : A \to A_0$;
    4. `ProfiniteOddPrimeCharacterStatement l` (`:41`): for $n^2 < l$, surjective homomorphisms $(a, b) : P \twoheadrightarrow (\mathbb{Z}/l\mathbb{Z})^2$ (when all $\mathbb{Z}/l\mathbb{Z}$-characters lift mod $l^2$), and $\theta \in \mathrm{VCh}(P)$ with $\|\theta\|_2 \le n$, vanishing outside $\ker a \cap \ker b$, $\theta(1) = l m$ ($l \nmid m$), and $\theta(g^{1 + l j}) = \theta(g)$, produces a locally constant map $T : P \to \mathbb{Z}/l\mathbb{Z}$ trivializing the Heisenberg $2$-cocycle: $T(g h) = T(g) + T(h) + a(g) b(h)$!
    Those four pro-$l$ targets are proved downstream in the `VirtualSections` / `ClassMaps` cluster (`T551`, `T556`, `T580`) importing `T475`.

---

## 3. The main theorems

- **Theorem 3.1 (Schur's lemma, orthonormality, virtual constituent Parseval identity, and Frobenius degree divisibility --- `schurLemmaMatrix_holds`, `irreducibleCharactersOrthonormal_holds`, `virtualCharacterConstituents_holds`, and `irreducibleDegreeDvdCard_holds`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Main:13, 17, 18, 19`).**
  `SchurLemmaMatrix`, `IrreducibleCharactersOrthonormal`, `VirtualCharacterConstituents`, and `IrreducibleDegreeDvdCard` ($d \mid |G|$ for every irreducible $d$-dimensional complex representation of a finite group $G$) hold unconditionally.

- **Theorem 3.2 (Class-function completeness and integer-inner-product recognition of virtual characters --- `irreducibleCharactersComplete_holds` and `integralityCriterion_holds`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Main:27, 28`).**
  1. (`irreducibleCharactersComplete_holds`, `:27`): Every class function $f : G \to \mathbb{C}$ on a finite group $G$ satisfying $\langle f, \xi \rangle = 0$ for every irreducible character $\xi$ vanishes identically ($f = 0$).
  2. (`integralityCriterion_holds`, `:28`): A class function $f : G \to \mathbb{C}$ is a virtual character (`IsVirtualCharacter f`) if and only if $\langle f, \eta \rangle \in \mathbb{Z}$ for every irreducible character $\eta$.

- **Theorem 3.3 (Compact-group virtual-character norm-$1$ irreducibility and unit-character homomorphism recognition --- `virtualCharacterFiniteQuotient_holds₂`, `normOneVirtualIrreducible_holds`, and `unitVirtualCharacterIsHom_holds`, `AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.Main:22, 24, 25`).**
  For every compact topological group $P$ and $\theta \in \mathrm{VCh}(P)$:
  1. (`virtualCharacterFiniteQuotient_holds₂`, `:22`): $\theta$ factors as a finite-group virtual character through $P / N'$ for every normal subgroup $N' \le N$ inside an open normal subgroup $N \trianglelefteq_o P$.
  2. (`normOneVirtualIrreducible_holds`, `:24`): If $[P : N_0]^{-1} \sum_{q \in P/N_0} |\theta(q)|^2 = 1$ (on an open normal subgroup $N_0$ leaving $|\theta|$ right-invariant) and $\operatorname{Re} \theta(1) > 0$, then $\theta = \operatorname{tr} \circ \rho$ for an irreducible locally constant representation $\rho : P \to_* M_d(\mathbb{C})$.
  3. (`unitVirtualCharacterIsHom_holds`, `:25`): If $|\theta(g)| = 1$ for all $g \in P$ and $\theta(1) = 1$, then $\theta$ is locally constant and multiplicative ($\theta(g h) = \theta(g) \theta(h)$).

---

## 4. The proofs, worked through

### 4.1 Algebraic-integer proof of Frobenius's theorem $d \mid |G|$ (`Eigenvalues/DegreeDividesOrder.lean:8`--`61`)

Look at how `deg_of` (`DegreeDividesOrder:42`--`61`) proves $d \mid |G|$ in 55 lines without group-algebra Wedderburn structure:
1. Form the central matrix $E := \sum_{g \in G} \operatorname{tr}(\rho(g^{-1})) \, \rho(g) \in M_d(\mathbb{C})$. Because $\operatorname{tr}(\rho(k g^{-1} k^{-1})) = \operatorname{tr}(\rho(g^{-1}))$, $E$ commutes with every $\rho(k)$ (`central_comm` at `CentralElement:26`), so matrix Schur's lemma (`schurLemmaMatrix_holds`) gives **$E = c \cdot I_d$** for some $c \in \mathbb{C}$ (`:45`)!
2. Taking traces and applying $\langle \chi_\rho, \chi_\rho \rangle = 1$ (`central_trace` at `CentralElement:36`) gives $\operatorname{tr}(E) = \sum_{g \in G} |\chi_\rho(g)|^2 = |G|$, while $\operatorname{tr}(c I_d) = c d$, so **$c = |G| / d \in \mathbb{Q}$** (`:46`--`53`)!
3. Now `scalar_integral` (`:8`--`40`) proves **$c$ is an algebraic integer** (`IsIntegral Z c`)! Let $R := \mathrm{integralClosure}(\mathbb{Z}, \mathbb{C}) \subset \mathbb{C}$. Since $\rho(g)^{|G|} = I_d$, $\rho(g)$ is diagonalizable (`diag_main`) into $|G|$-th roots of unity, so every trace $\operatorname{tr}(\rho(g^{-1}))$ lies in $R$ (`trace_integral` at `:13`)! Let $N := \mathrm{Span}_R\{\rho(k) : k \in G\} \le M_d(\mathbb{C})$. Since $G$ is finite, $N$ is a **finitely generated nonzero $R$-submodule** (`hNfg`, `hN0` at `:16`--`22`), and left multiplication by $E = c I_d$ maps $N \to N$ because $\operatorname{tr}(\rho(g^{-1})) \in R$ and $\rho(g) \rho(k) = \rho(g k) \in N$ (`hEN` at `:23`--`34`)! By the determinant/Cayley--Hamilton integrality trick (`isIntegral_of_smul_mem_submodule` at `:36`), $c$ is integral over $R$, hence integral over $\mathbb{Z}$ (`isIntegral_trans` at `:40`)!
4. Since $\mathbb{Z}$ is integrally closed in $\mathbb{Q}$ (`IsIntegrallyClosed.isIntegral_iff` at `:56`), $|G| / d \in \mathbb{Q} \cap R = \mathbb{Z}$, so $d \mid |G|$!

### 4.2 Schur-convolution proof of completeness and integrality (`ClassFunctions/Completeness.lean:7`--`75`)

1. **Vanishing of character convolutions (`conv_zero` at `:7`--`28`):** Let $f : G \to \mathbb{C}$ be a class function with $\langle f, \xi \rangle = 0$ for $\xi = \operatorname{tr} \circ \rho$ (`Irred rho`). Because $f$ is conjugation-invariant, $\sum_{g \in G} f(g) \rho(g^{-1})$ commutes with $\rho(k)$ for all $k \in G$, so Schur's lemma gives $\sum_{g \in G} f(g) \rho(g^{-1}) = c I_d$ (`:12`--`18`). Taking traces yields $c d = \sum_g f(g) \xi(g^{-1}) = \sum_g f(g) \overline{\xi(g)} = |G| \langle f, \xi \rangle = 0$, so $c = 0$ (`:20`--`26`)! Multiplying $0 = \sum_g f(g) \rho(g^{-1})$ on the right by $\rho(h)$ and taking traces gives **$\sum_{g \in G} f(g) \xi(g^{-1} h) = 0$ for every $h \in G$** (`:27`--`28`)!
2. **Regular-character Fourier inversion (`comp_of` at `:30`--`43`):** Decompose the regular representation character $\chi_{\mathrm{reg}}(u) = |G| \delta_{u, 1}$ (`isMatrixRepCharacter_regular`) into irreducible constituents $\chi_{\mathrm{reg}} = \sum_{\xi \in s} m_\xi \xi$ via `virtualCharacterConstituents_holds` (`:33`). Then for any $h \in G$, $|G| f(h) = \sum_{g \in G} f(g) \chi_{\mathrm{reg}}(g^{-1} h) = \sum_{\xi \in s} m_\xi \sum_{g \in G} f(g) \xi(g^{-1} h) = 0$ by Step 1 (`:35`--`42`), so $f = 0$!
3. **Integer-inner-product recognition (`int_of` at `:45`--`75`):** Since $\langle \chi_{\mathrm{reg}}, \eta \rangle = \eta(1) = d_\eta > 0$, **every** irreducible character $\eta$ of $G$ appears in the finite constituent set $s$ of $\chi_{\mathrm{reg}}$ (`hs` at `:49`--`55`)! Subtracting $\sum_{\xi \in s} k_\xi \xi$ ($k_\xi = \langle f, \xi \rangle \in \mathbb{Z}$) from $f$ produces a class function orthogonal to every irreducible character $\eta$ (`:56`--`71`), which vanishes by `comp_of`, exhibiting $f = \sum_{\xi \in s} k_\xi \xi$ in the virtual-character additive subgroup `vcGroup G`!

### 4.3 Compact-group norm-$1$ irreducibility and unit-character multiplicativity (`ClassFunctions/NormOne.lean:7`--`69`)

- Given $\theta \in \mathrm{VCh}(P)$ on a compact group $P$, `virtualCharacterFiniteQuotient_holds` (`:9`) descends $\theta$ to a virtual character $\theta'$ on a finite quotient $P / N$. Quotient-mean invariance (`nrm_main` at `:16`) transfers the $L^2$-norm $1$ assumption from $P / N_0$ to $P / N$, giving $\sum_{q \in P/N} |\theta'(q)|^2 = |P / N|$.
- Applying `virtualCharacterConstituents_holds` to $\theta' = \sum_{\xi \in s} m_\xi \xi$ (`m_\xi \in \mathbb{Z} \setminus \{0\}`) gives $\sum_{\xi \in s} m_\xi^2 = 1$ (`h6` at `:24`), which forces $|s| = 1$ (`h9` at `:32`) and $m_\xi = \pm 1$! Since $\operatorname{Re} \theta(1) = m_\xi d > 0$ and $d > 0$, $m_\xi = -1$ is impossible (`hm` at `:38`--`44`), so $m_\xi = +1$ and $\theta = \operatorname{tr}(\rho \circ \pi_N)$ is irreducible!
- Specializing `normOneVirtualIrreducible_of_constituents` to $N_0 = \top$ when $|\theta(g)| = 1$ identically and $\theta(1) = 1$ (`unitVirtualCharacterIsHom_of_constituents` at `:54`--`69`) produces an irreducible representation $\rho : P \to_* M_d(\mathbb{C})$ with $d = \operatorname{tr}(I_d) = \theta(1) = 1$, whose $1 \times 1$ trace is multiplicative!

---

## 5. What we learn

- **Regular-character decomposition yields finite-ness of $\mathrm{Irr}(G)$, Fourier completeness, and Brauer/Artin integrality in 45 lines (`Completeness.lean:30`--`75`):** Once Maschke trace-splitting decomposes *any* single representation into irreducibles, applying it to $\chi_{\mathrm{reg}}$ simultaneously proves that $\mathrm{Irr}(G)$ is a finite `Finset` $s$ (bounded by $|G|$) and replaces Peter--Weyl / matrix-coefficient orthogonality by the single Schur-convolution lemma `conv_zero`!
- **Why pro-$l$ virtual-section lifting requires $l > n^4$ or $l > n^2$ (`Statement.lean:16, 41`):** Over small primes $l \le n^2$, distinct sums of $n$ $l$-th roots of unity can collide or cancel mod $l$, and non-homomorphic functions can mimic degree-$n$ characters on cyclic subgroups; imposing $n^4 < l$ (`ProfiniteExponentialSumCharacter`) or $n^2 < l$ (`ProfiniteOddPrimeCharacterStatement`) separates $L^2$-norms of virtual characters sharply enough to extract genuine $\mathbb{F}_l$-homomorphisms and Heisenberg $2$-cocycle trivializations.

---

## 6. Human sources

- Jean-Pierre Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics **42**, Springer-Verlag, New York, 1977, Part I, Ch. 1--2 & Part II, Ch. 6, 9 (Schur's lemma, character orthonormality, completeness on class functions, Frobenius's theorem $d \mid |G|$ via algebraic integers, and virtual-character norm-$1$ irreducibility).
- I. Martin Isaacs, *Character Theory of Finite Groups*, Pure and Applied Mathematics **69**, Academic Press, New York, 1976; corr. reprint Dover, 1994, Ch. 2--3 (algebraic-integer central-character proof of $d \mid |G|$ and generalized/virtual character inner-product criteria).
- *Unfound constructions after literature search:* The four large-prime pro-$l$ virtual-character homomorphism, orbit-lifting, Sylow-transfer, and Heisenberg $2$-cocycle extraction formulations (`ProfiniteExponentialSumCharacter`, `ProfiniteHomFamilyLemma`, `ProfiniteTransferLemma`, `ProfiniteOddPrimeCharacterStatement` in `Statement.lean:16`--`50`): none found (searched: `"virtual character" "pro-l group" "exponential sum" "n^4 < l"`, `"virtual character" "Heisenberg" "T(gh) = T(g) + T(h) + a(g)b(h)" "pro-l"`).

---
