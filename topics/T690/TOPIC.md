# Topic T690: `AutomorphicForms.GeneralLinear.InducedParameters`

Attributed to: `Gemini 4 Carbon at high effort`.

## 1. What the topic builds and why

When an automorphic representation or Galois/Artin motive over a finite extension $K/F$ of number fields is automorphically induced from $\mathrm{GL}_n(\mathbb{A}_K)$ to $\mathrm{GL}_{[K:F]n}(\mathbb{A}_F)$ (the Langlands-Arthur automorphic induction adjoint to base change), its unramified local Euler factor at a finite place $v \in \mathrm{Pl}(F)$ must satisfy Shapiro's identity
$$\prod_{w \mid v} \prod_{\alpha \in a(w)} \bigl(1 - \alpha\, q_w^{-s}\bigr)^{-1} \;=\; \prod_{w \mid v} \prod_{\alpha \in a(w)} \bigl(1 - \alpha\, (q_v^{-s})^{f(w/v)}\bigr)^{-1} \;=\; \prod_{\gamma \in \mathrm{ind}_K(a)(v)} \bigl(1 - \gamma\, q_v^{-s}\bigr)^{-1},$$
where $f(w/v) = [\mathcal{O}_K/\mathfrak{P}_w : \mathcal{O}_F/\mathfrak{p}_v]$ is the residue inertia degree. Factoring $1 - \alpha X^{f(w/v)} = \prod_{\gamma^{f(w/v)} = \alpha} (1 - \gamma X)$ shows that at the level of formal Satake multisets (`Sys`), induction replaces each parameter $\alpha \in a(w)$ at each prime $w \mid v$ by the multiset of its $f(w/v)$-th complex roots.

Topic `T690` (`1` file, `15` lines, `1` declaration; `0` in-topic `theorem` declarations, proved across `2` files and `191` lines in `T004` `AutomorphicForms.GeneralLinear.Proofs.InducedParameters.{UnramifiedPlaces, ProjectionFormula}` and wired into `T360` `AutomorphicForms.GeneralLinear.EveryPlace.Assembly`) formulates the five-part formal Satake-induction proposition `St_prj` (`AutomorphicForms.GeneralLinear.InducedParameters.Statement:11`):
1. the **Frobenius-reciprocity / projection formula** $\mathrm{ind}_K(a \otimes \mathrm{res}_K(\beta))(v) = \mathrm{ind}_K(a)(v) \otimes \beta(v)$ whenever $0 \notin \beta(v)$;
2. compatibility with **real-shifted isobaric evaluations** (`IsobaricUniqueness.ev`) using $q_w = q_v^{f(w/v)}$;
3. compatibility with **complex conjugation** (`cj`);
4. **fiber locality** (dependence of $\mathrm{ind}_K(a)(v)$ only on $a(w)$ for $w \mid v$); and
5. **degree bounds and unramified exact degree** $n \le |\mathrm{ind}_K(a)(v)| \le [K:F]n$, with equality $|\mathrm{ind}_K(a)(v)| = [K:F]n$ whenever the absolute discriminant $\mathrm{discr}(K)$ does not lie in $\mathfrak{p}_v$.

In `out/MAP.md` (`MAP_5.md`), `AutomorphicForms.GeneralLinear.InducedParameters.Statement` is imported by `T681` (`RationalPlaces`), `T682` (`TemperedProducts`), and `T004` (`Proofs.InducedParameters`), lying in the import closure of `16`+ `Results.*` theorems (including `Results.StandardLFunctions.*`, `Results.RankinSelbergLFunctions.*`, `Results.ArtinConjecture.*`, `Results.Functoriality.*`, and `Results.RamanujanConjecture.*`).

## 2. The definitions

The single declaration of `T690` resides in namespace `GeneralLinearForms.InducedParameters` and links five ambient formal Satake operations on `Sys k := Pl k -> Multiset C`:

- **Ambient Satake operations consumed by `St_prj`**:
  - `ten` (`AutomorphicForms.GeneralLinear.EveryPlace.Statement:185`): $\mathrm{ten}(A, B) := A.\mathrm{bind}(z \mapsto B.\mathrm{map}(z \cdot -))$, the formal Rankin-Selberg tensor product of Satake multisets.
  - `cj` (`AutomorphicForms.GeneralLinear.Background.Defs:28`): $\mathrm{cj}(a)(v) := (a(v)).\mathrm{map}(\overline{\,\cdot\,})$.
  - `res` (`AutomorphicForms.GeneralLinear.Background.Defs:48`): for a number-field extension $K/F$ and $\beta : \mathrm{Sys}\,F$,
    $$\mathrm{res}_K(\beta)(w) \;:=\; \bigl(\beta(w \cap \mathcal{O}_F)\bigr).\mathrm{map}\bigl(z \mapsto z^{f(w / (w \cap \mathcal{O}_F))}\bigr),$$
    corresponding to base-change / restriction of Frobenius from $\mathrm{Frob}_v$ to $\mathrm{Frob}_w = \mathrm{Frob}_v^{f(w/v)}$.
  - `ind` (`AutomorphicForms.GeneralLinear.WhittakerExponentBound.InducedParameters:11`): for $a : \mathrm{Sys}\,K$ and $v \in \mathrm{Pl}(F)$,
    $$\mathrm{ind}_K(a)(v) \;:=\; \sum_{w \in \{w \in \mathrm{Pl}(K) : w \cap \mathcal{O}_F = v\}}^{\mathrm{finsum}} (a(w)).\mathrm{bind}\bigl(\mathrm{Polynomial.nthRoots}(f(w/v))\bigr),$$
    where $\mathrm{Polynomial.nthRoots}(f, z) = (X^f - C(z)).\mathrm{roots}$ is the multiset of $f$-th roots of $z$ in $\mathbb{C}$ (counted with algebraic multiplicity, so $|\mathrm{nthRoots}(f, 0)| = f$).
  - `IsobaricUniqueness.ev` (`AutomorphicForms.GeneralLinear.IsobaricUniqueness.IsobaricSums:14`): for $m : \mathrm{Multiset}(\mathbb{R} \times \mathrm{Sys}\,K)$, $\mathrm{ev}(m)(w) := m.\mathrm{bind}((x, c) \mapsto (c(w)).\mathrm{map}(\alpha \mapsto \alpha \cdot q_w^x))$.
  - *Classical comparison & naming flag:* **Variant** of the unramified Langlands parameters of $\mathrm{Ind}_{W_K}^{W_F}(\sigma)$. At primes $w \mid v$ unramified over $F$ ($e(w/v) = 1$), $\sum_{w \mid v} f(w/v) = [K:F]$ so $\mathrm{ind}_K(a)(v)$ has full degree $[K:F]n$. At ramified primes ($e(w/v) > 1$), `ind` intentionally omits the missing $(e(w/v) - 1)f(w/v)n$ ramified zeros rather than padding by $0$, so $|\mathrm{ind}_K(a)(v)| = (\sum_{w \mid v} f(w/v)) n$ can be strictly smaller than $[K:F]n$; Clause 5 of `St_prj` tracks this exact drop and restores equality outside $\mathrm{discr}(K)$.

- **`St_prj`** (`AutomorphicForms.GeneralLinear.InducedParameters.Statement:11`):
  Asserts that for all number fields $F, K$ with an `Algebra F K` structure, every $v \in \mathrm{Pl}(F)$, and every $a : \mathrm{Sys}\,K$:
  1. $\forall \beta : \mathrm{Sys}\,F,\; 0 \notin \beta(v) \implies \mathrm{ind}_K(w \mapsto \mathrm{ten}(a(w), \mathrm{res}_K(\beta)(w)))(v) = \mathrm{ten}(\mathrm{ind}_K(a)(v), \beta(v))$;
  2. $\forall m : \mathrm{Multiset}(\mathbb{R} \times \mathrm{Sys}\,K),\; \mathrm{ind}_K(\mathrm{ev}(m))(v) = m.\mathrm{bind}((x, c) \mapsto (\mathrm{ind}_K(c)(v)).\mathrm{map}(\gamma \mapsto \gamma \cdot q_v^x))$;
  3. $\mathrm{ind}_K(\mathrm{cj}(a))(v) = (\mathrm{ind}_K(a)(v)).\mathrm{map}(\overline{\,\cdot\,})$;
  4. $\forall a' : \mathrm{Sys}\,K,\; (\forall w,\; w \cap \mathcal{O}_F = v \implies a(w) = a'(w)) \implies \mathrm{ind}_K(a)(v) = \mathrm{ind}_K(a')(v)$;
  5. $\forall n \in \mathbb{N},\; (\forall w,\; w \cap \mathcal{O}_F = v \implies |a(w)| = n) \implies n \le |\mathrm{ind}_K(a)(v)| \le [K:F]n \;\land\; \bigl((\mathrm{discr}(K) : \mathcal{O}_F) \notin \mathfrak{p}_v \implies |\mathrm{ind}_K(a)(v)| = [K:F]n\bigr)$.

## 3. The main theorems

`T690` contains `0` in-topic `theorem` declarations; `St_prj` is proved in `T004` across `UnramifiedPlaces.lean` and `ProjectionFormula.lean`:

1. **Multiset $f$-th root projection and scaling identities (`roots_mul`, `bind_nthRoots_tensor_map_pow`, `bind_nthRoots_bind_map_mul_pow`)**
   - *Proved theorems:* `AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces:9`, `AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces:76`, and `AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces:86`.
   - *Mathematical statement:* For every $f \in \mathbb{N}$, $z \in \mathbb{C}$, and $c \in \mathbb{C}^\times$, $(\mathrm{nthRoots}(f, z)).\mathrm{map}(\cdot * c) = \mathrm{nthRoots}(f, z c^f)$. Consequently, for any multisets $A, \beta$ in $\mathbb{C}$ with $0 \notin \beta$,
     $$\bigl(\mathrm{ten}(A, \beta.\mathrm{map}(b \mapsto b^f))\bigr).\mathrm{bind}(\mathrm{nthRoots}(f)) \;=\; \mathrm{ten}\bigl(A.\mathrm{bind}(\mathrm{nthRoots}(f)), \beta\bigr).$$

2. **Relative unramifiedness outside the absolute discriminant (`unram` and `unram'`)**
   - *Proved theorems:* `AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces:94` and `AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces:115`.
   - *Mathematical statement:* For any extension of number fields $K/k$ and any finite place $w \in \mathrm{Pl}(K)$ whose restriction $v = w \cap \mathcal{O}_k$ satisfies $(\mathrm{discr}(K) : \mathcal{O}_k) \notin \mathfrak{p}_v$, the relative ramification index $e(w/v) = w.\mathrm{asIdeal.ramificationIdx}(\mathcal{O}_k)$ equals $1$.

3. **Formal Satake projection formula and unramified degree (`main` / `St_prj`)**
   - *Statement contract:* `AutomorphicForms.GeneralLinear.InducedParameters.Statement:11` (`GeneralLinearForms.InducedParameters.St_prj`).
   - *Proved theorem:* `AutomorphicForms.GeneralLinear.Proofs.InducedParameters.ProjectionFormula:10` (`GeneralLinearForms.Proofs_2.InducedProjectionFormula.main`, namespace `Proofs` subscript `2`).
   - *Mathematical statement:* $\mathrm{NumberFieldPlaces.St\_q1} \to \mathrm{NumberFieldPlaces.St\_up} \to \mathrm{GodementJacquet.St\_fib} \to St_{\mathrm{prj}}$.

## 4. The proofs, worked through

### Proof of `St_prj` (`AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces` and `AutomorphicForms.GeneralLinear.Proofs.InducedParameters.ProjectionFormula`)

1. **Root-set bijection under nonzero scaling and conjugation** (`AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces:9`--`47`):
   - In `roots_mul` (`AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces:9`), if $f = 0$ or $z = 0$ both sides simplify immediately (`nthRoots_zero_right` gives $f$ copies of $0$ on both sides). For $f > 0$, $z \neq 0$, and $c \neq 0$, both $X^f - z$ and $X^f - z c^f$ are separable over $\mathbb{C}$ (`separable_X_pow_sub_C`), so their root multisets are duplicate-free (`Nodup`). Because multiplication by $c \neq 0$ is injective (`mul_left_injective_0 hc`), `Multiset.Nodup.ext` reduces multiset equality to set membership: $y^f = z \implies (y c)^f = z c^f$, and conversely $x^f = z c^f \implies (x c^{-1})^f = z$. (Note that injectivity of $\cdot * c$ is precisely where $0 \notin \beta(v)$ is used!)
   - In `roots_conj` (`AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces:30`), the same `Nodup.ext` argument applied to the injective ring involution `starRingEnd C` proves $(\mathrm{nthRoots}(f, z)).\mathrm{map}(\overline{\,\cdot\,}) = \mathrm{nthRoots}(f, \overline{z})$.
   - In `card_nth` and `card_bind_nth` (`AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces:49`, `:53`), `IsAlgClosed.card_roots_eq_natDegree` gives $|\mathrm{nthRoots}(f, z)| = \deg(X^f - z) = f$ for all $z \in \mathbb{C}$, so $|A.\mathrm{bind}(\mathrm{nthRoots}(f))| = |A| \cdot f$.
2. **Fiber decomposition over $w \mid v$** (`AutomorphicForms.GeneralLinear.Proofs.InducedParameters.ProjectionFormula:10`--`16`):
   Given $F, K, v, a$, applying `St_fib` (`AutomorphicForms.GeneralLinear.GodementJacquet.InducedSystems:25`) yields the finite set $T = \{w \in \mathrm{Pl}(K) : w \cap \mathcal{O}_F = v\}$ satisfying the fundamental identity $\sum_{w \in T} e(w/v) f(w/v) = [K:F]$, $e(w/v) > 0$ for all $w \in T$, and $\mathrm{ind}_K(c)(v) = \sum_{w \in T} (c(w)).\mathrm{bind}(\mathrm{nthRoots}(f(w/v)))$. Meanwhile `St_up` (`AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement:15`) gives a prime $w_0 \mid v$ (`hex`), $f(w/v) \ge 1$, and $q_w = q_v^{f(w/v)}$.
3. **Verifying Clauses 1--4 term-by-term over $w \in T$** (`AutomorphicForms.GeneralLinear.Proofs.InducedParameters.ProjectionFormula:17`--`46`):
   - *Clause 1 (projection formula):* For $w \in T$, $\mathrm{res}_K(\beta)(w) = (\beta(v)).\mathrm{map}(b \mapsto b^{f(w/v)})$. Applying `bind_nthRoots_tensor_map_pow` (`AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces:76`) at each $w \in T$ and summing over $T$ via `sum_bind'` (`AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces:57`) pulls $\beta(v)$ out of the sum to yield $\mathrm{ten}(\mathrm{ind}_K(a)(v), \beta(v))$.
   - *Clause 2 (real-shifted isobaric sums):* Because $q_w^{x_1} = (q_v^{f(w/v)})^{x_1} = (q_v^{x_1})^{f(w/v)}$ (`AutomorphicForms.GeneralLinear.Proofs.InducedParameters.ProjectionFormula:31`--`34`, using $q_v > 0$ from `St_q1`), `bind_nthRoots_bind_map_mul_pow` (`AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces:86`) with $c(x) = q_v^{x_1} \neq 0$ commutes $f(w/v)$-th roots past multiplication by $q_v^{x_1}$.
   - *Clause 3 (conjugation) and Clause 4 (locality):* Follow immediately by mapping `roots_conj` and $a(w) = a'(w)$ across $\sum_{w \in T}$ (`AutomorphicForms.GeneralLinear.Proofs.InducedParameters.ProjectionFormula:38`--`46`).
4. **Degree bounds and unramifiedness outside $\mathrm{discr}(K)$ (Clause 5)** (`AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces:94`--`122` and `AutomorphicForms.GeneralLinear.Proofs.InducedParameters.ProjectionFormula:47`--`65`):
   - By `card_bind_nth`, $|\mathrm{ind}_K(a)(v)| = (\sum_{w \in T} f(w/v)) \cdot n$. Since there exists $w_0 \in T$ with $f(w_0/v) \ge 1$, the sum is $\ge 1$; since $e(w/v) \ge 1$ for every $w \in T$, $\sum_{w \in T} f(w/v) \le \sum_{w \in T} e(w/v) f(w/v) = [K:F]$, giving $n \le |\mathrm{ind}_K(a)(v)| \le [K:F]n$.
   - When $(\mathrm{discr}(K) : \mathcal{O}_F) \notin \mathfrak{p}_v$, then for every $w \in T$, $\mathrm{discr}(K)$ cannot lie in $\mathfrak{P}_w$, hence cannot be divisible by the rational prime generator $g \in \mathbb{Z}$ of $\mathfrak{P}_w \cap \mathbb{Z}$. In `unram` (`AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces:94`), Mathlib's Dedekind discriminant theorem `NumberField.not_dvd_discr_iff_forall_liesOver` gives `Algebra.IsUnramifiedAt Z w.asIdeal`, which restricts scalars from $\mathbb{Z}$ to $\mathcal{O}_F$ (`Algebra.IsUnramifiedAt.of_restrictScalars`) to force $e(w/v) = 1$ (`Ideal.ramificationIdx_eq_one_of_isUnramifiedAt`). Substituting $e(w/v) = 1$ into $\sum_{w \in T} e(w/v) f(w/v) = [K:F]$ yields $|\mathrm{ind}_K(a)(v)| = [K:F]n$.

## 5. What we learn

- **Purely multiset-level Frobenius reciprocity for Satake parameters:** Formulating Satake induction via `(a w).bind (nthRoots (f(w/v)))` turns the Euler-factor projection formula $L_v(s, \mathrm{Ind}_K^F(\pi) \otimes \chi) = L_K(s, \pi \otimes (\chi \circ \mathrm{N}_{K/F}))$ and real-shift compatibility $L_K(s - x, \pi) = L_F(s - x, \mathrm{Ind}_K^F(\pi))$ into exact finite-multiset identities (`bind_nthRoots_tensor_map_pow`, `bind_nthRoots_bind_map_mul_pow`) that hold prime-by-prime before any analytic convergence of global $L$-series is invoked.

## 6. Human sources

- **Emil Artin**, *Ueber eine neue Art von $L$-Reihen*, Abhandlungen aus dem Mathematischen Seminar der Hamburgischen Universitaet **3** (1924), 89--108, Sections 2--3 (inductive invariance of local Euler factors $1 - \alpha (q_v^{-s})^{f(w/v)} = \prod_{\zeta^{f(w/v)} = \alpha} (1 - \zeta q_v^{-s})$ and projection formula $\mathrm{Ind}_K^F(\rho \otimes \mathrm{Res}_K^F \sigma) \simeq \mathrm{Ind}_K^F(\rho) \otimes \sigma$).
- **James Arthur and Laurent Clozel**, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*, Annals of Mathematics Studies, vol. 120, Princeton University Press, Princeton, NJ, 1989, Chapter 3, Section 6 (unramified Satake parameters under cyclic/soluble base change $\mathrm{res}_K$ and automorphic induction $\mathrm{ind}_K$).
- **Juergen Neukirch**, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften, vol. 322, Springer-Verlag, Berlin, 1999, Chapter I, Proposition 8.2 and Chapter III, Corollary 2.12 ($\sum_{w \mid v} e(w/v) f(w/v) = [K:F]$ and unramifiedness of primes not dividing the discriminant).
