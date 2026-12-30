# Topic T546: `ArtinConjecture.GaloisFields.GroupTheory`

- **Topic ID:** `T546` (`ArtinConjecture.GaloisFields.GroupTheory`, `5` modules, `322` lines, `11` declarations; Priority `3`, `order = 527`).
- **AI Authorship and Attribution:** Written by `Gemini 4 Carbon at high effort` from direct primary Lean source inspection of `constantterm/gln` (commit `2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474`).

---

## 1. What the topic builds and why

`ArtinConjecture.GaloisFields.GroupTheory` consists of five self-contained modules (`JordanTheorem.{Unitarization,NoSmallSubgroups,SmallElementsCommute,UnitaryCase,Main}`, `322` lines total, importing only `Mathlib` and the statement file `BoundedConductorFiniteness`) that give a complete, logarithm-free proof of **Jordan's theorem on finite complex linear groups** (`jordan_holds` at `ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.Main:7`): for every dimension $n \in \mathbb{N}$, there exists a bound $J(n) \in \mathbb{N}$ such that every finite subgroup $G \le \mathrm{GL}_n(\mathbb{C})$ contains an abelian subgroup $A \le G$ of index $[G : A] \le J(n)$.

Its exact place on the proof routes in `out/MAP.md` (Section 1.3.A and Trunk A, Section 2.1) is the bounded-conductor local representation finiteness step in the Galois-field base-change and converse-theorem pipeline:
- `jordan_holds` (`ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.Main:7`) discharges the hypothesis `Jordan` (`ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness:9`) inside `NFinCond` (`ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness:17`) in `ArtinConjecture.GaloisFields.LFunctions` (`T023`).
- Combined with Krasner finiteness `FinSub` (`ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness:11`, finiteness of open subgroups of bounded index $\le J(n)$ in a local Weil group $W_F$), Jordan's theorem proves `FinCond` (`ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness:14`): up to unramified character twists, a local non-archimedean field admits only *finitely many* irreducible Weil--Deligne representations of dimension $\le n$ and Artin conductor $\le c$ (because twisting makes the projective/finite-image part factor through a finite group of projective matrices, whose Jordan abelian subgroup of index $\le J$ defines one of finitely many open subgroups $H \le W_F$ over which the representation is induced from bounded-conductor characters).
- Downstream, `FinCond` feeds the Galois-field base-change and soluble-layer descent into `ArtinAllFields.EF.heads` (`ArtinConjecture.AllFields.EveryField.Main:19`, `T011`) -> `ReciprocityAllWeights.transfers` (`Reciprocity.AllWeights.AutomorphicForms.Transfers.Main:4`) -> `23` of the `29` `Results.*` target theorems.

---

## 2. The definitions

- **`ArtinGalois.WeilRepBoundedConductorFiniteness.Jordan` (`ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness:9`):** Defined formally as the proposition
  $$\forall n \in \mathbb{N},\; \exists J \in \mathbb{N},\; \forall G \le \mathrm{GL}(\operatorname{Fin}(n), \mathbb{C}),\; \operatorname{Finite}(G) \implies \exists A \le G,\; (\forall a, b \in A,\, a b = b a) \wedge A.\operatorname{relIndex}(G) \le J,$$
  where for $A \le G$, Mathlib's `A.relIndex G` equals the index $[G : A] = |(A.\operatorname{subgroupOf}(G)).\operatorname{index}|$.
  - *Comparison with the classical notion (explicit Lean-name vs. definition flag):* Classical statements of Jordan's theorem (1878) assert the existence of a **normal** abelian subgroup $A \trianglelefteq G$ of index $[G : A] \le J(n)$ (and yield explicit bounds such as Schur's or Collins's $(n+1)!$ for $n \ge 71$). Lean's proposition `Jordan` omits `A.Normal` from its conclusion (`A <= G` and `Comm` and `A.relIndex G <= J` only) and leaves $J(n)$ non-explicit (obtained by covering a compact ball in $M_n(\mathbb{C})$ by open balls of radius $1/4$). Note two mathematical points: (1) any abelian subgroup $A \le G$ of index $\le J$ automatically yields a *normal* abelian subgroup $\bigcap_{g \in G/A} g A g^{-1}$ of index $\le J!$, and (2) the actual subgroup $A = X^{-1} \langle \{h \in X G X^{-1} : \|h - I\|_2 < 1/2\} \rangle X$ constructed in `UnitaryCase` (`ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.UnitaryCase:22-25`) **is** normal in $G$, because $X G X^{-1} \subset \mathrm{U}(n)$ and the $L^2$-operator norm $\|h - I\|_2$ is invariant under unitary conjugation (`norm_mul_unitary_matrix` and `norm_unitary_mul_matrix` at `ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.NoSmallSubgroups:14,18`); Lean simply does not package `Normal` into `Jordan` because `NFinCond` only needs finite index $[G : A] \le J$.

---

## 3. The main theorems

1. **Weyl Unitarization of Finite Complex Linear Groups (`exists_conj_mem_unitary_of_finite`, `ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.Unitarization:10`):** For every $n \in \mathbb{N}$ and every finite subgroup $G \le \mathrm{GL}_n(\mathbb{C})$, there exists $X \in \mathrm{GL}_n(\mathbb{C})$ such that $X g X^{-1} \in \mathrm{U}(n)$ for all $g \in G$.

2. **No Small Finite Subgroups in the Open Unit Operator-Norm Ball (`nss`, `ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.NoSmallSubgroups:22`):** Equip $M_n(\mathbb{C})$ with the $L^2$-operator ($C^*$-algebra) norm $\|\cdot\|$. If $K \le \mathrm{GL}_n(\mathbb{C})$ is a finite subgroup such that $\|k - I\| < 1$ for every $k \in K$, then $K = \{I\}$.

3. **Frobenius--Bieberbach Commutativity of Radius-$1/2$ Unitary Elements (`small_comm`, `ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.SmallElementsCommute:33`):** Let $H \le \mathrm{GL}_n(\mathbb{C})$ be a finite subgroup contained in $\mathrm{U}(n)$. For all $a, b \in H$, if $\|a - I\| < 1/2$ and $\|b - I\| < 1/2$, then $a b = b a$.

4. **Jordan's Theorem for Unitary and General Finite Linear Groups (`jordan_unitary` at `ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.UnitaryCase:14` and `jordan_holds` at `ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.Main:7`):** For every $n \in \mathbb{N}$, there exists $J \in \mathbb{N}$ (specifically, the cardinality of a finite open-ball cover of radius $1/4$ of the compact closed ball $\overline{B}(0, \|I\|) \subset M_n(\mathbb{C})$) such that every finite subgroup $G \le \mathrm{GL}_n(\mathbb{C})$ contains an abelian subgroup $A \le G$ with $[G : A] \le J$.

---

## 4. The proofs, worked through

### Step 1: Weyl Unitarization via $C^*$-Continuous Functional Calculus (`exists_conj_mem_unitary_of_finite`)

In `ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.Unitarization:10-50`:
- Average the positive-definite matrices $h^* h$ over the finite group $G$: $M = \sum_{h \in G} h^* h \in M_n(\mathbb{C})$. Since each $h \in \mathrm{GL}_n(\mathbb{C})$ is invertible, each $h^* h$ is strictly positive definite (`Matrix.PosDef.conjTranspose_mul_self`), so $M$ is positive definite (`Matrix.posDef_sum`) and satisfies $g^* M g = M$ for every $g \in G$ by right-translation reindexing (`Equiv.mulRight`, line `25`).
- Extract a Hermitian square root $Y = Y^* \in M_n(\mathbb{C})$ satisfying $Y^2 = M$ via continuous functional calculus (`CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts`, line `29`). Since $Y^2 = M \in \mathrm{GL}_n(\mathbb{C})$, $Y$ is invertible (`X = hYu.unit \in \mathrm{GL}_n(\mathbb{C})`).
- For every $g \in G$, $(Y g Y^{-1})^* (Y g Y^{-1}) = (Y^{-1})^* (g^* Y^2 g) Y^{-1} = (Y^{-1})^* M Y^{-1} = (Y^{-1})^* Y^* (Y Y^{-1}) = (Y Y^{-1})^* = I$, proving $X g X^{-1} \in \mathrm{U}(n)$.

### Step 2: Logarithm-Free Idempotent Proof of No Small Finite Subgroups (`nss`)

**Conceptual idea.** Textbook proofs that $\mathrm{GL}_n(\mathbb{C})$ has no non-trivial finite subgroups inside $\|k - I\| < 1$ (or $< \sqrt{2}$) usually diagonalize $k$ and inspect roots of unity on $S^1$, or use the matrix exponential/logarithm. `NoSmallSubgroups.lean` proves `nss` for the *full* radius-$1$ ball $\|k - I\| < 1$ in pure $C^*$/Banach-algebra arithmetic using only the Reynolds group-averaging idempotent!

**Step-by-step derivation (`ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.NoSmallSubgroups:22-82`):**
1. Let $N = |K| \ge 1$ and form the group average $p = \frac{1}{N} \sum_{k \in K} k \in M_n(\mathbb{C})$. Left multiplication by any $h \in K$ permutes $K$, so $h p = p$ for all $h \in K$ (`hp`, line `39`), and averaging $h p = p$ over $h \in K$ yields $p^2 = p$ (`hpp`, line `45`).
2. Set $q = I - p$. Then $q$ is also an idempotent: $q^2 = (I - p)^2 = I - 2p + p^2 = I - p = q$ (`hqq`, line `49`).
3. Rewrite $q = \frac{1}{N} \sum_{k \in K} (I - k)$. By the triangle inequality and the hypothesis $\|k - I\| < 1$ for all $k \in K$ (a non-empty sum since $I \in K$... wait: for $k = I$, $\|I - I\| = 0 < 1$, so every term is strictly $< 1$!),
   $$\|q\| \le \frac{1}{N} \sum_{k \in K} \|I - k\| < \frac{1}{N} \cdot N = 1 \quad (\text{`hqn`, line `59`}).$$
4. Because $q^2 = q$ and the $L^2$-operator norm is submultiplicative, $\|q\| = \|q^2\| \le \|q\|^2$, i.e. $\|q\|(1 - \|q\|) \le 0$. Since $0 \le \|q\| < 1$, this forces $\|q\| = 0$, hence $q = 0$ (`hq0`, line `72`) and $p = I$.
5. Finally, for every $k \in K$, $k = k I = k p = p = I$ (`line 79-82`)!

### Step 3: Well-Founded Commutator Descent (`small_comm`)

**Conceptual idea.** Following Frobenius's 1911 simplification of Bieberbach's commutator trick, if $x, b \in H \subset \mathrm{U}(n)$ both lie at distance $< 1/2$ from $I$, their group commutator $c = x b x^{-1} b^{-1}$ is *strictly closer* to $I$ than $x$ is: $\|c - I\| = \|x b - b x\| \le 2 \|x - I\| \|b - I\| < \|x - I\|$. Because $H$ is **finite**, strict descent on $d(x) = \|x - I\|$ is well-founded! By induction hypothesis, $c$ already commutes with $b$. Once $c$ commutes with $b$, conjugation $x b^j x^{-1} = (x b x^{-1})^j = (c b)^j = c^j b^j$ shows that *every* power $c^j$ is the commutator of $x$ with the unitary matrix $b^j$, bounding $\|c^j - I\| \le 2 \|x - I\| < 1$ uniformly for all $j \in \mathbb{Z}$, and `nss` kills $c$!

**Step-by-step derivation (`ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.SmallElementsCommute:11-85`):**
1. **Unitary commutator estimates (`norm_commutator_sub_one_eq`, `comm_le`, `comm_le_u`, lines `11-31`):** Since $y x \in \mathrm{U}(n)$ preserves the $L^2$-operator norm (`CStarRing.norm_mul_coe_unitary`), $\|c - I\| = \|(c - I) y x\| = \|x y - y x\|$. Writing $a b - b a = (a - I)(b - I) - (b - I)(a - I)$ gives $\|a b - b a\| \le 2 \|a - I\| \|b - I\|$ (`comm_le`), while writing $a u - u a = (a - I) u - u (a - I)$ for $u \in \mathrm{U}(n)$ gives $\|a u - u a\| \le 2 \|a - I\|$ (`comm_le_u`).
2. **Well-founded induction on $d(x) = \|x - I\|$ (`lines 39-63`):** Because $H$ is finite, the strict relation $d(x') < d(x)$ on $H$ is irreflexive and transitive, hence well-founded (`Finite.wellFounded_of_trans_of_irrefl`). Given $x, b \in H$ with $d(x) < 1/2$ and $d(b) < 1/2$, if $d(x) = 0$ then $x = I$ commutes with $b$. If $d(x) > 0$, set $c = x b x^{-1} b^{-1} \in H$. Then
   $$d(c) = \|x b - b x\| \le 2 d(x) d(b) < 2 d(x) \cdot \frac{1}{2} = d(x) < \frac{1}{2},$$
   so the induction hypothesis applies to $c$ and $b$, yielding $c b = b c$ (`hcb`, line `63`)!
3. **Uniform power bound and `nss` (`lines 64-83`):** Since $x b x^{-1} = c b$ and $c b = b c$, raising to any integer power $j \in \mathbb{Z}$ gives $x b^j x^{-1} = (c b)^j = c^j b^j$, i.e. $c^j (b^j x) = x b^j$ (`hpow`, line `64`). For every element $c^j$ of the cyclic subgroup $K = \langle c \rangle \le H$, since $b^j \in \mathrm{U}(n)$, `comm_le_u` yields
   $$\|c^j - I\| = \|x b^j - b^j x\| \le 2 d(x) < 2 \cdot \frac{1}{2} = 1.$$
   Applying `nss` to the finite subgroup $K = \langle c \rangle$ gives $c = I$, i.e. $x b = b x$!

### Step 4: Compact $1/4$-Ball Covering and Final Assembly (`jordan_unitary` and `jordan_holds`)

1. **Unitary case (`ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.UnitaryCase:14-64`):** Since $M_n(\mathbb{C})$ is finite-dimensional over $\mathbb{R}$, the closed ball $\overline{B}(0, \|I\|)$ is compact and admits a finite cover by open balls of radius $1/4$ with finite center set $t \subset M_n(\mathbb{C})$ (`finite_cover_balls_of_compact`, line `19`). Set $J = |t|$. For any finite $H \le \mathrm{U}(n)$, let $S = \{g \in H : \|g - I\| < 1/2\}$ and $A = \langle S \rangle \le H$. By `small_comm`, elements of $S$ pairwise commute, so $A = \langle S \rangle$ is abelian (`Subgroup.isMulCommutative_closure`, line `26`). Every $h \in H \subset \mathrm{U}(n)$ has $\|h\| = \|I \cdot h\| = \|I\|$, so $h \in \overline{B}(0, \|I\|)$ lies within $< 1/4$ of some chosen center $\operatorname{ctr}(h) \in t$. Mapping each left coset $q \in H / A$ to $\operatorname{ctr}(q.\mathrm{out}) \in t$ is injective: if $\operatorname{ctr}(q_1.\mathrm{out}) = \operatorname{ctr}(q_2.\mathrm{out}) = y$, unitary left-invariance of the norm (`eq_inv_sub` + `norm_unitary_mul_matrix`) gives
   $$\|q_1.\mathrm{out}^{-1} q_2.\mathrm{out} - I\| = \|q_2.\mathrm{out} - q_1.\mathrm{out}\| \le \|q_2.\mathrm{out} - y\| + \|y - q_1.\mathrm{out}\| < \frac{1}{4} + \frac{1}{4} = \frac{1}{2},$$
   so $q_1.\mathrm{out}^{-1} q_2.\mathrm{out} \in S \subset A$ and $q_1 = q_2$. Thus $[H : A] \le |t| = J$ (`Nat.card_le_card_of_injective`).
2. **General linear case (`ArtinConjecture.GaloisFields.GroupTheory.JordanTheorem.Main:7-28`):** Conjugating $G \le \mathrm{GL}_n(\mathbb{C})$ into $H = X G X^{-1} \subset \mathrm{U}(n)$ via `exists_conj_mem_unitary_of_finite`, applying `jordan_unitary` to obtain $A' \le H$ with $[H : A'] \le J$, and pulling back $A = X^{-1} A' X = A'.\operatorname{comap}(\operatorname{MulAut.conj}(X))$ preserves commutativity and relative index (`Subgroup.relIndex_comap`), proving `jordan_holds`.

---

## 5. What we learn

- **A 60-line eigenvalue-free, logarithm-free proof of no small finite subgroups (`nss`):** Replacing spectral decomposition or matrix logarithms by the group-average idempotent $p = \frac{1}{|K|} \sum_{k \in K} k$ and its complement $q = I - p$ (`q^2 = q` and $\|q\| < 1 \implies q = 0 \implies k = k p = I$) works in **any** normed ring or Banach algebra over a field of characteristic $0$ (where $|K|$ is invertible with $\||K|^{-1}\| = |K|^{-1}$), including infinite-dimensional $C^*$-algebras and operator algebras!
- **Finiteness turns metric contraction into well-founded induction without taking limits:** In Frobenius's commutator argument (`small_comm`), one does not need an infinite sequence of iterated commutators converging to $1$: restricting $d(x) = \|x - I\|_2$ to the finite set $H$ makes $<$ immediately well-founded (`Finite.wellFounded_of_trans_of_irrefl`), so a single induction step gives $c b = b c$, and `nss` on $\langle c \rangle$ finishes in one step.

---

## 6. Human sources

- C. Jordan, *Memoire sur les equations differentielles lineaires a integrale algebrique*, Journal fur die reine und angewandte Mathematik 84 (1878), pp. 89--215 (Book II, Section 2, pp. 110--120).
- L. Bieberbach, *Uber die Bewegungsgruppen der Euklidischen Raume (Erste Abhandlung)*, Mathematische Annalen 70 (1911), no. 3, pp. 297--336.
- G. Frobenius, *Uber den von L. Bieberbach gefundenen Beweis eines Satzes von C. Jordan*, Sitzungsberichte der Koniglich Preussischen Akademie der Wissenschaften zu Berlin (1911), pp. 241--248.
- T. Tao, *Hilbert's Fifth Problem and Related Topics*, Graduate Studies in Mathematics 153, American Mathematical Society, Providence, RI (2014), Section 1.1, Theorem 1.1.13 (pp. 17--20).

The proof architecture in `T546` -- Weyl unitarization (`Unitarization.lean`), commutativity of unitary elements within operator-norm radius $1/2$ proved by descending induction on $\|x - I\|$ via $x b^j x^{-1} = c^j b^j$ (`SmallElementsCommute.lean`), and finite $1/4$-ball packing on $\mathrm{U}(n)$ (`UnitaryCase.lean`) -- is a direct formalization of Frobenius's 1911 proof simplifying Bieberbach (1911) (expounded in modern operator-norm form in Tao 2014, Section 1.1), combined with the Banach-algebra Reynolds-idempotent proof of `nss` (`NoSmallSubgroups.lean`).

---
