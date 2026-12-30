# Topic T679: `AutomorphicForms.GeneralLinear.SaturatedPlaceSets`

Attributed to: `Gemini 4 Carbon at high effort`.

## 1. What the topic builds and why

Throughout `AutomorphicForms.GeneralLinear`, unramified Satake-parameter systems, congruent automorphic levels, and base-change / soluble-tower induction arguments operate relative to a finite set of excluded finite places $S \subset \mathrm{Pl}(K)$ of a number field $K$. Arbitrary finite subsets $S \subset \mathrm{Pl}(K)$ are not closed under Galois conjugation or rational-prime fibers and need not contain the ramified primes of $K/\mathbb{Q}$. To pass between arbitrary finite bad-place sets $S$ and integer-level bad-place sets cut out by a single nonzero positive rational integer $N \in \mathbb{N}$ (which automatically contain all places dividing every rational prime $p \mid N$, and also all primes dividing $\mathrm{discr}(K)$ whenever $K$ is neither totally real nor CM), the library defines the predicate `LevelPlaces` (`AutomorphicForms.GeneralLinear.EveryPlace.Statement:230`).

Topic `T679` (`2` files, `18` lines, `2` declarations; `0` in-topic `theorem` declarations, proved in the `25`-line `T004` module `AutomorphicForms.GeneralLinear.Proofs.SaturatedPlaceSets.Existence` and wired into `T360` `AutomorphicForms.GeneralLinear.EveryPlace.Assembly`) formulates the cofinality contract `St_sat` asserting that every finite set of finite places $S \in \mathrm{Finset}(\mathrm{Pl}\,K)$ is contained in a superset $S' \supseteq S$ satisfying `LevelPlaces S'`, together with the reduction interface `SaturatedPlaceSetsImplication`.

In `out/MAP.md` (`MAP_5.md`), `AutomorphicForms.GeneralLinear.SaturatedPlaceSets.Statement` is imported by `T597` (`SolubleTowers`), `T642` (`StandardFunctionalEquation`), and `T004` (`Proofs.SaturatedPlaceSets`), placing it in the import closure of `16`+ `Results.*` theorems (including `Results.StandardLFunctions.*`, `Results.RankinSelbergLFunctions.*`, `Results.ArtinConjecture.*`, `Results.Functoriality.*`, and `Results.RamanujanConjecture.*`).

## 2. The definitions

Both declarations reside in namespace `GeneralLinearForms.SaturatedPlaceSets` and refer to `GeneralLinearForms.SatakeSystemBackground.LevelPlaces`:

- **`LevelPlaces` (ambient definition consumed by `T679`)** (`AutomorphicForms.GeneralLinear.EveryPlace.Statement:230`):
  For a number field $K$ and a finite set of nonzero prime ideals $S : \mathrm{Finset}(\mathrm{Pl}\,K)$ (`Pl K` is the height-one spectrum of $\mathcal{O}_K$), `LevelPlaces S` holds if there exists $N \in \mathbb{N}$ with $N \neq 0$ such that:
  1. either $K$ is totally real (`IsTotallyReal K`), or $K$ is a CM field (`IsCMField K`), or the absolute discriminant $\mathrm{discr}(K) \in \mathbb{Z}$ divides $N$ (`discr K | N`); and
  2. for every $v \in \mathrm{Pl}(K)$, $v \in S \iff (N : \mathcal{O}_K) \in \mathfrak{p}_v$.
  - *Classical comparison & naming flag:* **Variant** of the classical rational-integer place set $S_N = \{v \in \mathrm{Pl}(K) : v \mid N\}$: the Lean definition explicitly bundles the discriminant-divisibility condition $\mathrm{discr}(K) \mid N$ whenever $K$ is outside the totally-real/CM base class, ensuring that $S_N$ contains all finite primes of $K$ ramified over $\mathbb{Q}$ along general soluble towers (`T597`). (Compare `FieldClass.LevelPlaces` in `T644` `FieldClassBasics`.)

- **`St_sat`** (`AutomorphicForms.GeneralLinear.SaturatedPlaceSets.Statement:9`):
  $$St_{\mathrm{sat}} \;:=\; \forall (K : \mathrm{Type})\, [\mathrm{Field}\,K]\, [\mathrm{NumberField}\,K]\, (S : \mathrm{Finset}(\mathrm{Pl}\,K)),\; \exists S' \supseteq S,\; \mathrm{LevelPlaces}(S').$$
  - *Classical comparison:* **Same** cofinality of rational-integer-divisibility place sets $S_N$ (with $\mathrm{discr}(K) \mid N$) inside the directed poset of finite subsets of $\mathrm{Pl}(K)$.

- **`SaturatedPlaceSetsImplication`** (`AutomorphicForms.GeneralLinear.SaturatedPlaceSets.Implication:5`):
  $$\mathrm{SaturatedPlaceSetsImplication} \;:=\; \mathrm{NumberFieldPlaces.St\_q1} \to \mathrm{NumberFieldPlaces.St\_q3} \to St_{\mathrm{sat}},$$
  where `St_q1` (`AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement:10`) asserts $q_v \ge 2$, infinitude of $\mathrm{Pl}(k)$, and $q_v^{i u} = 1$ rigidity, and `St_q3` (`AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement:13`) asserts finiteness and norm bound of $\{v \in \mathrm{Pl}(k) : \alpha \in \mathfrak{p}_v\}$ for $\alpha \in \mathcal{O}_k \setminus \{0\}$.
  - *Classical comparison & naming flag:* **Interface wrapper** for modular wiring in `T360`. Although `SaturatedPlaceSetsImplication` takes `St_q1` and `St_q3` as antecedent hypotheses, the proof in `AutomorphicForms.GeneralLinear.Proofs.SaturatedPlaceSets.Existence:23` ignores both hypotheses (`fun _ _ _ _ _ S => exists_levelPlaces_superset S`) and discharges finiteness directly from Mathlib's Dedekind-domain lemma `Ideal.finite_factors`.

## 3. The main theorems

`T679` contains `0` in-topic `theorem` declarations; its two `Prop` contracts are proved in `AutomorphicForms.GeneralLinear.Proofs.SaturatedPlaceSets.Existence`:

1. **Cofinality of discriminant-saturated integer-level place sets (`exists_levelPlaces_superset` / `St_sat`)**
   - *Statement contract:* `AutomorphicForms.GeneralLinear.SaturatedPlaceSets.Statement:9` (`GeneralLinearForms.SaturatedPlaceSets.St_sat`).
   - *Proved theorem:* `AutomorphicForms.GeneralLinear.Proofs.SaturatedPlaceSets.Existence:8` (`GeneralLinearForms.Proofs_2.SaturatedPlaceSetExistence.exists_levelPlaces_superset`, namespace `Proofs` subscript `2`).
   - *Mathematical statement:* For every number field $F$ and every finite set of finite places $S \subset \mathrm{Pl}(F)$, there exists a finite set of finite places $S' \subset \mathrm{Pl}(F)$ with $S \subseteq S'$ and a nonzero natural number $N \in \mathbb{N} \setminus \{0\}$ divisible by $\mathrm{discr}(F)$ such that
     $$S' \;=\; \{v \in \mathrm{Pl}(F) : (N : \mathcal{O}_F) \in \mathfrak{p}_v\},$$
     and hence `LevelPlaces S'` holds.

2. **Implication interface (`main` / `SaturatedPlaceSetsImplication`)**
   - *Statement contract:* `AutomorphicForms.GeneralLinear.SaturatedPlaceSets.Implication:5` (`GeneralLinearForms.SaturatedPlaceSets.SaturatedPlaceSetsImplication`).
   - *Proved theorem:* `AutomorphicForms.GeneralLinear.Proofs.SaturatedPlaceSets.Existence:23` (`GeneralLinearForms.Proofs_2.SaturatedPlaceSetExistence.main`).
   - *Mathematical statement:* $\mathrm{NumberFieldPlaces.St\_q1} \to \mathrm{NumberFieldPlaces.St\_q3} \to St_{\mathrm{sat}}$.

## 4. The proofs, worked through

### Proof of `exists_levelPlaces_superset` and `main` (`AutomorphicForms.GeneralLinear.Proofs.SaturatedPlaceSets.Existence:8`--`23`)

1. **Constructing the positive integer multiple $N$** (`AutomorphicForms.GeneralLinear.Proofs.SaturatedPlaceSets.Existence:10`--`12`):
   Given $S : \mathrm{Finset}(\mathrm{Pl}\,F)$, define
   $$N \;:=\; |\mathrm{discr}(F)| \cdot \prod_{v \in S} \mathrm{N}(\mathfrak{p}_v) \;\in\; \mathbb{N},$$
   where $\mathrm{N}(\mathfrak{p}_v) = \mathrm{Ideal.absNorm}(v.\mathrm{asIdeal}) = |\mathcal{O}_F / \mathfrak{p}_v|$. Because the absolute discriminant of a number field is nonzero (`NumberField.discr_ne_zero F`, so $|\mathrm{discr}(F)| \neq 0$) and every $v \in \mathrm{Pl}(F)$ is a nonzero prime ideal of the Dedekind domain $\mathcal{O}_F$ (`v.ne_bot`, so $\mathrm{N}(\mathfrak{p}_v) \neq 0$ by `Ideal.absNorm_eq_zero_iff`), the product $N$ is nonzero (`hN : N != 0`).
2. **Finiteness of the prime-divisor locus of $(N)$ in $\mathcal{O}_F$** (`AutomorphicForms.GeneralLinear.Proofs.SaturatedPlaceSets.Existence:13`--`15`):
   Since $N \neq 0$ and $\mathcal{O}_F$ has characteristic zero, the principal ideal $I = (N) = \mathrm{Ideal.span}\{(N : \mathcal{O}_F)\} \subset \mathcal{O}_F$ is nonzero (`Ideal.span_singleton_eq_bot`). Every $v \in \mathrm{Pl}(F)$ with $(N : \mathcal{O}_F) \in \mathfrak{p}_v$ divides $I$ (`Ideal.dvd_span_singleton`), so `{v : Pl F | (N : O_F) in v.asIdeal}` is a subset of the finite set of prime factors of $I$ (`Ideal.finite_factors`). Setting $S' := \mathrm{fin.toFinset}$ gives the equivalence $v \in S' \iff (N : \mathcal{O}_F) \in \mathfrak{p}_v$ for all $v \in \mathrm{Pl}(F)$.
3. **Inclusion $S \subseteq S'$ and discriminant divisibility** (`AutomorphicForms.GeneralLinear.Proofs.SaturatedPlaceSets.Existence:16`--`21`):
   - For any $v \in S$, `Finset.dvd_prod_of_mem` writes $\prod_{w \in S} \mathrm{N}(\mathfrak{p}_w) = \mathrm{N}(\mathfrak{p}_v) \cdot c$, so in $\mathcal{O}_F$ one has $(N : \mathcal{O}_F) = |\mathrm{discr}(F)| \cdot \mathrm{N}(\mathfrak{p}_v) \cdot c$. Since every ideal contains its own absolute norm (`Ideal.absNorm_mem : (Ideal.absNorm v.asIdeal : O_F) in v.asIdeal`), ideal absorption on the left and right gives $(N : \mathcal{O}_F) \in \mathfrak{p}_v$, hence $v \in S'$.
   - Because $\mathrm{discr}(F) \mid |\mathrm{discr}(F)|$ in $\mathbb{Z}$ (`Int.dvd_natAbs`), $\mathrm{discr}(F)$ divides $N = |\mathrm{discr}(F)| \cdot \prod_{v \in S} \mathrm{N}(\mathfrak{p}_v)$, satisfying the third disjunct `.inr (.inr ...)` of `LevelPlaces S'` unconditionally for every number field $F$.
4. **Wiring `main`** (`AutomorphicForms.GeneralLinear.Proofs.SaturatedPlaceSets.Existence:23`): abstracts over `St_q1`, `St_q3`, and $F$ and applies `exists_levelPlaces_superset S`.

## 5. What we learn

- **Uniform discriminant saturation avoids case-splitting on field classes:** Including $|\mathrm{discr}(F)|$ directly in the witness $N = |\mathrm{discr}(F)| \prod_{v \in S} \mathrm{N}(\mathfrak{p}_v)$ satisfies the disjunction `IsTotallyReal F \/ IsCMField F \/ discr F | N` of `LevelPlaces` through its third branch for *every* number field $F$ simultaneously, avoiding any case distinction on whether $F$ is totally real or CM while ensuring all ramified primes of $F/\mathbb{Q}$ lie in $S'$ when needed downstream in `T597` (`SolubleTowers`).

## 6. Human sources

- **Richard Dedekind**, *Supplement XI: Ueber die Theorie der ganzen algebraischen Zahlen*, in P. G. Lejeune Dirichlet, *Vorlesungen ueber Zahlentheorie*, 4th ed., Vieweg, Braunschweig, 1894, Sections 163--177, and **Juergen Neukirch**, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften, vol. 322, Springer-Verlag, Berlin, 1999, Chapter I, Theorem 3.3 and Section 8 (unique prime-ideal factorization in rings of integers $\mathcal{O}_F$, finiteness of prime divisors of $(N)$, and $\mathrm{N}(\mathfrak{p}) \in \mathfrak{p}$).
