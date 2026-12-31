# Topic T587: `AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Combinatorics`

Attributed to: `Gemini 4 Carbon at high effort`.

## 1. What the topic builds and why

When computing Cech sheaf cohomology $\check{H}^n(\mathcal{U}, \mathcal{F})$ on a scheme equipped with a linearly ordered affine open cover (`OrderedAffineCover` in `T013` `AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes`), one constantly passes between **alternating** Cech $n$-cochains (defined on all $(n+1)$-tuples of indices and transforming by $\mathrm{sgn}(\sigma)$ under $\sigma \in S_{n+1}$) and **strictly ordered** Cech $n$-cochains (defined only on strictly increasing $(n+1)$-tuples $i_0 < i_1 < \dots < i_n$). Checking that the restriction map from alternating cochains to ordered cochains is a cochain map -- i.e., commutes with the simplicial face-deletion differential $\delta = \sum_{i=0}^n (-1)^i d_i^*$ where $d_i$ omits slot $i$ via `Fin.succAbove i` -- reduces to two finite-simplex identities:
1. how the sign $\mathrm{sgn}(\sigma)$ of a permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}(n + 1))$ relates to the sign $\mathrm{sgn}(\tau)$ of the induced permutation $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$ after deleting a single index $j$ and its image $\sigma(j)$; and
2. how sorting an injective $(n + 1)$-tuple (`Tuple.sort u`) interacts with omitting the $i$-th entry ($u \circ i.\mathrm{succAbove}$).

Topic `T587` (`2` files, `112` lines, `4` declarations across `Permutations.SignOfDeletedPermutation` and `Tuples.SortingSuccAbove`) proves both identities cleanly on Mathlib's `Equiv.Perm`, `Fin.succAbove`, and `Tuple.sort`. In `out/MAP.md` (`MAP_6.md`), `T587` imports `Mathlib` (`2` edges) and `T075` (`Proofs.OpenCommand`, `2` edges) and is imported by `T013` (`AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes`, `4` edges), lying via `T013` in the module-import closure of all `29 / 29` `Results.*` theorems.

## 2. The definitions

Topic `T587` introduces `0` new `def` or `structure` types, operating directly on three standard Mathlib primitives:

- **`Fin.succAbove`, `Fin.cycleRange`, and `Equiv.Perm.decomposeFin`** (used in `AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Combinatorics.Permutations.SignOfDeletedPermutation:9`--`:58`):
  - For $j \in \mathrm{Fin}(n + 1)$, `j.succAbove : Fin n -> Fin (n + 1)` is the strictly increasing order-embedding skipping $j$ ($k \mapsto k$ for $k < j$ and $k \mapsto k + 1$ for $k \ge j$); `Fin.cycleRange j` is the $(j + 1)$-cycle $(0\; 1\; \dots\; j)^{-1}$ sending $j \mapsto 0$ with sign $(-1)^j$; and `Equiv.Perm.decomposeFin` ($\mathrm{Perm}(\mathrm{Fin}(n + 1)) \simeq \mathrm{Fin}(n + 1) \times \mathrm{Perm}(\mathrm{Fin}\,n)$) factors any permutation $\sigma'$ via $\sigma'(0)$ and a residual permutation on $\mathrm{Fin}\,n$.
  - *Classical comparison:* **Same** standard simplicial face operators $\partial_j : [n - 1] \hookrightarrow [n]$ and symmetric-group coset decompositions $S_{n+1} / S_n$.

- **`Tuple.sort`** (used in `AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Combinatorics.Tuples.SortingSuccAbove:8`--`:43`):
  - For a linearly ordered type $\iota$ and tuple $u : \mathrm{Fin}(n + 1) \to \iota$, `Tuple.sort u : Perm (Fin (n + 1))` is the stable sorting permutation characterized by `Tuple.eq_sort_iff`: $u \circ s$ is monotone and preserves index order on ties ($a < b \wedge u(s(a)) = u(s(b)) \implies s(a) < s(b)$).
  - *Classical comparison:* **Same** canonical sorting permutation putting an $(n + 1)$-simplex of distinct cover indices into strictly increasing order.

## 3. The main theorems

1. **Factorization and sign of a permutation upon deleting one element (`Equiv.Perm.exists_comp_succAbove_eq_succAbove_comp_and_sign_eq`)**
   - *Source:* `AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Combinatorics.Permutations.SignOfDeletedPermutation:58` (internal proof `solution` at line `8`).
   - *Mathematical statement:* For every $n \in \mathbb{N}$, $\sigma \in \mathrm{Perm}(\mathrm{Fin}(n + 1))$, and $j \in \mathrm{Fin}(n + 1)$, there exists $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$ such that
     $$\forall k \in \mathrm{Fin}\,n,\quad \sigma\bigl(j.\mathrm{succAbove}(k)\bigr) \;=\; (\sigma(j)).\mathrm{succAbove}\bigl(\tau(k)\bigr)$$
     and, in $\mathbb{Z}^\times = \{\pm 1\}$,
     $$\mathrm{sgn}(\sigma) \;=\; (-1)^{(j : \mathbb{N}) + (\sigma(j) : \mathbb{N})} \, \mathrm{sgn}(\tau).$$

2. **Commutation of tuple sorting with simplicial face deletion (`Tuple.succAbove_sort_comp_succAbove_eq`)**
   - *Source:* `AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Combinatorics.Tuples.SortingSuccAbove:45` (internal proof `solution` at line `7`).
   - *Mathematical statement:* Let $\iota$ be a linearly ordered type and $u : \mathrm{Fin}(n + 1) \to \iota$ an **injective** tuple. Then for every $i \in \mathrm{Fin}(n + 1)$ and $k \in \mathrm{Fin}\,n$:
     $$i.\mathrm{succAbove}\Bigl(\mathrm{Tuple.sort}(u \circ i.\mathrm{succAbove})(k)\Bigr) \;=\; \mathrm{Tuple.sort}(u)\Bigl(\bigl((\mathrm{Tuple.sort}\,u)^{-1}(i)\bigr).\mathrm{succAbove}(k)\Bigr).$$

## 4. The proofs, worked through

### Proof 1: Cyclic-prefix normalization to slot $0$ (`AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Combinatorics.Permutations.SignOfDeletedPermutation:10`--`:50`)

1. **Shifting $j$ and $\sigma(j)$ to $0$:** Define $\sigma' := \mathrm{cycleRange}(\sigma(j)) \cdot \sigma \cdot (\mathrm{cycleRange}(j))^{-1} \in \mathrm{Perm}(\mathrm{Fin}(n + 1))$ (line 13). Because $(\mathrm{cycleRange}(j))^{-1}(0) = j$ (`Fin.cycleRange_symm_zero`) and $\mathrm{cycleRange}(\sigma(j))(\sigma(j)) = 0$ (`Fin.cycleRange_self`), we have $\sigma'(0) = 0$ (`h_sigma'_0`, line 14).
2. **Extracting $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$:** Let $(d_1, d_2) := \mathrm{Equiv.Perm.decomposeFin}(\sigma')$ (line 19). Since $\mathrm{decomposeFin}^{-1}(d_1, d_2)(0) = d_1$, $\sigma'(0) = 0$ forces $d_1 = 0$ (`hd1`, line 22). When $d_1 = 0$, the swap $(0\;\; d_1)$ is trivial, so $\sigma'(x.\mathrm{succ}) = (d_2(x)).\mathrm{succ}$ for every $x \in \mathrm{Fin}\,n$ (`hsucc`, line 26). Set $\tau := d_2$.
3. **Verifying `succAbove` intertwining and sign:** Writing $\sigma = (\mathrm{cycleRange}(\sigma(j)))^{-1} \cdot \sigma' \cdot \mathrm{cycleRange}(j)$ (`h1`, line 30), Mathlib's `Fin.cycleRange_succAbove` ($\mathrm{cycleRange}(j)(j.\mathrm{succAbove}(k)) = k.\mathrm{succ}$) and `Fin.cycleRange_symm_succ` ($(\mathrm{cycleRange}(\sigma(j)))^{-1}(m.\mathrm{succ}) = (\sigma(j)).\mathrm{succAbove}(m)$) give
   $$\sigma\bigl(j.\mathrm{succAbove}(k)\bigr) \;=\; (\mathrm{cycleRange}(\sigma(j)))^{-1}\bigl(\sigma'(k.\mathrm{succ})\bigr) \;=\; (\mathrm{cycleRange}(\sigma(j)))^{-1}\bigl((\tau(k)).\mathrm{succ}\bigr) \;=\; (\sigma(j)).\mathrm{succAbove}(\tau(k)).$$
   For the sign (lines 35--48), `decomposeFin.symm_sign` with $d_1 = 0$ gives $\mathrm{sgn}(\sigma') = \mathrm{sgn}(\tau)$ (`hs`), while `Perm.sign_mul` and `Fin.sign_cycleRange` ($\mathrm{sgn}(\mathrm{cycleRange}(m)) = (-1)^m$) give $\mathrm{sgn}(\sigma') = (-1)^{\sigma(j)} \mathrm{sgn}(\sigma) (-1)^j$ (`hs'`). Multiplying both sides by $(-1)^{\sigma(j)} (-1)^j$ and using $((-1)^m)^2 = 1$ in $\mathbb{Z}^\times$ (`Int.units_mul_self`) yields $\mathrm{sgn}(\sigma) = (-1)^{j + \sigma(j)} \mathrm{sgn}(\tau)$.

### Proof 2: Subtype restriction and `Tuple.eq_sort_iff` uniqueness (`AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Combinatorics.Tuples.SortingSuccAbove:8`--`:38`)

1. **Constructing the candidate permutation $\tau$:** Set $s := \mathrm{Tuple.sort}(u) \in \mathrm{Perm}(\mathrm{Fin}(n + 1))$ and $p := s^{-1}(i)$, so $s(p) = i$ (lines 10--12). Because $s$ is bijective with $s(p) = i$, $s$ restricts to an equivalence $e : \{x \mid x \neq p\} \simeq \{x \mid x \neq i\}$ (`s.subtypeEquiv`, line 14). Composing with the order-bijections `finSuccAboveEquiv p` ($\mathrm{Fin}\,n \simeq \{x \mid x \neq p\}$) and `(finSuccAboveEquiv i).symm` produces $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$ satisfying $i.\mathrm{succAbove}(\tau(k)) = s(p.\mathrm{succAbove}(k))$ for all $k \in \mathrm{Fin}\,n$ (`h_tau`, line 17).
2. **Identifying $\tau = \mathrm{Tuple.sort}(u \circ i.\mathrm{succAbove})$:** By `Tuple.eq_sort_iff` (line 24), it suffices to check:
   - *Monotonicity:* For $a \le b$ in $\mathrm{Fin}\,n$, $p.\mathrm{succAbove}(a) \le p.\mathrm{succAbove}(b)$ (`Fin.strictMono_succAbove`), so $u(i.\mathrm{succAbove}(\tau(a))) = u(s(p.\mathrm{succAbove}(a))) \le u(s(p.\mathrm{succAbove}(b))) = u(i.\mathrm{succAbove}(\tau(b)))$ by `Tuple.monotone_sort u` (lines 26--29).
   - *No ties for $a < b$:* If $u(i.\mathrm{succAbove}(\tau(a))) = u(i.\mathrm{succAbove}(\tau(b)))$, injectivity of $u$ (`hu`), $s$, and `p.succAbove` (`Fin.succAbove_right_injective`) forces $a = b$, contradicting $a < b$ (lines 30--35).
   Rewriting $s(p.\mathrm{succAbove}(k)) = i.\mathrm{succAbove}(\tau(k))$ via $\tau = \mathrm{Tuple.sort}(u \circ i.\mathrm{succAbove})$ gives the theorem (line 36).

## 5. What we learn

1. **Injectivity makes `Tuple.sort` purely order-theoretic:** In general, `Tuple.sort` has a subtle stability condition on equal entries; restricting to injective tuples (`hu : Function.Injective u`, which holds on every non-degenerate Cech simplex because repeated indices vanish on alternating cochains!) eliminates tie-breaking in 5 lines and makes face deletion commute strictly with sorting via $p = s^{-1}(i)$.
2. **Cech sign cancellation in one line:** Applying Theorem 1 to $\sigma = s^{-1}$ and $j = i$ (so $\sigma(i) = s^{-1}(i) = p$) shows that the permutation $\tau = \mathrm{Tuple.sort}(u \circ i.\mathrm{succAbove})$ from Theorem 2 satisfies $(-1)^i \mathrm{sgn}(\tau^{-1}) = (-1)^p \mathrm{sgn}(s^{-1})$, which is the exact sign identity comparing the $i$-th unsorted Cech face with the $p$-th sorted Cech face!
3. **Transferable methods:** Both lemmas are pure `Mathlib`-level combinatorics facts directly reusable for simplicial homology, exterior/Koszul wedge-deletion signs, and Laplace determinant expansion along an arbitrary row $j$ and column $\sigma(j)$ (where $(-1)^{j + \sigma(j)} \mathrm{sgn}(\tau) = \mathrm{sgn}(\sigma)$ is the exact cofactor sign formula!).

## 6. Human sources

- **Jean-Pierre Serre**, *Faisceaux algebriques coherents*, Annals of Mathematics (2) **61** (1955), no. 2, 197--278, No. 20, Proposition 2, and **Robin Hartshorne**, *Algebraic Geometry*, Graduate Texts in Mathematics, vol. 52, Springer-Verlag, New York-Heidelberg, 1977, Chapter III, Section 4, Lemma 4.2 (comparison of ordered and alternating Cech cochain complexes via sorting permutations and face-deletion signs).
- **Nicolas Bourbaki**, *Elements de mathematique. Algebre*, Chapitres 1 a 3, Hermann, Paris, 1970, Chapitre III, Section 8 (cofactor / row-column deletion sign formula $\varepsilon(\sigma) = (-1)^{j + \sigma(j)} \varepsilon(\tau)$ in $S_{n+1}$).
