# T682: `AutomorphicForms.GeneralLinear.TemperedProducts` --- Vanishing of Isobaric Real Shifts in Tensor Products with One Tempered Factor via Triple Rankin--Selberg Pole Associativity

*Walkthrough written by `Gemini 4 Carbon at high effort`.*

## 1. What the topic builds and why

`T682` (`AutomorphicForms.GeneralLinear.TemperedProducts`, `1` statement file `Statement.lean`, `18` lines, proved in `1` proof module `AutomorphicForms.GeneralLinear.Proofs.TemperedProducts.Main`, `79` lines, and wired at `AutomorphicForms.GeneralLinear.EveryPlace.Assembly:3212`) formulates and proves `GeneralLinearForms.TemperedProducts.St_h0` (`AutomorphicForms.GeneralLinear.TemperedProducts.Statement:15`): in any valid abstract cuspidal Satake theory $\Theta$ ($\Theta.\mathrm{Ok}$) over a number field $k$ admitting isobaric tensor products off $S$ ($\mathrm{ProdOff}(\Theta, S)$), if $a$ and $b$ are cuspidal Satake systems off $S$ and **$b$ is tempered off $S$** ($\|z\| = 1$ for every $v \notin S$ and $z \in b(v)$), then in any shifted-isobaric decomposition
$$a \otimes b \;=\; \boxplus_{(x_i, \rho_i) \in m} \rho_i \otimes |\det|^{x_i} \qquad (\mathrm{Tm}(\Theta, S, a, b, m))$$
into cuspidal summands $\rho_i$ ($\Theta.\mathrm{Cusp}(S, \rho_i)$) with real shifts $x_i \in \mathbb{R}$, **every real shift vanishes ($x_i = 0$)** --- **without assuming that $a$ or any $\rho_i$ is tempered**!

Why is this asymmetric one-factor-temperedness lemma a linchpin of the word-means and Ramanujan bootstrap in `AutomorphicForms.GeneralLinear`?
1. **Bootstrapping tensor-power and word-mean bounds before Ramanujan is known for $a$:** When proving Ramanujan ($|\alpha_{v, i}| = 1$) for a general cuspidal system $a$, one repeatedly tensors $a$ with auxiliary representations $b$ whose temperedness is already known (such as Artin/monomial/CM-induced representations or Steinberg/Gaussian-model covers!). Before Ramanujan is proved for $a$, an abstract isobaric product $a \otimes b$ ($\mathrm{Tm}(\Theta, S, a, b, m)$) is only known a priori to decompose into unitary/central-normalized cuspidal systems $\rho_i$ **twisted by unknown real determinant exponents $q_v^{x_i}$** ($x_i \in \mathbb{R}$)! If nonzero shifts $x_i \ne 0$ could appear, tensoring by $b$ could amplify the maximum Satake modulus by $q_v^{x_i}$ at every step, ruining moment/trace-mean estimates (`TraceMeans.St_word` and `Results.words`).
2. **Feeding `GammaPoleCount` and `TraceMeans`:** Look directly at `EveryPlace/Assembly.lean:4253`--`4261`: `s_TemperedProducts_St_h0` (via `tempered_weak_product_has_no_shifts`) is fed directly into `GammaPoleCount` (`St_main`, `St_th`, `St_top`, `real_parameters_of_lifts_and_base_change`) and into `TraceMeans` (`St_word`), lying in the closure of **`16+` `Results.*` theorems** (and via `EveryPlace`, `23/29` `Results.*` theorems, including `Results.Main.words` and `Results.Ramanujan`).

---

## 2. The definitions

We inspect the exact Lean definition in `TemperedProducts/Statement.lean` and the predicates from `PairGroupings` that it links.

- **`GeneralLinearForms.TemperedProducts.St_h0`** (`AutomorphicForms.GeneralLinear.TemperedProducts.Statement:15`):
  $$\mathrm{St\_h0} \;:\Longleftrightarrow\; \forall \Theta : \mathrm{CuspFormTheory},\; \Theta.\mathrm{Ok} \implies \forall k,\, S \subset \mathrm{Pl}(k),\, a,\, b,\, m,\quad \mathrm{ProdOff}(\Theta, S) \implies \Theta.\mathrm{Cusp}(S, a) \implies \Theta.\mathrm{Cusp}(S, b) \implies \mathrm{Tm}(\Theta, S, a, b, m) \implies \bigl(\forall v \notin S,\; \forall z \in b(v),\; \|z\| = 1\bigr) \implies \forall x \in m,\; x.1 = 0.$$
  Unpacking the `PairGroupings` predicates read directly from `Proofs/TemperedProducts/Main.lean`:
  - $\Theta : \mathrm{CuspFormTheory}$ with $\Theta.\mathrm{Ok}$ equips every number field $k$ and finite bad set $S \subset \mathrm{Pl}(k)$ with a predicate $\Theta.\mathrm{Cusp}(S, c)$ on Satake multiset systems $c : \mathrm{Pl}(k) \to \mathrm{Multiset}\ \mathbb{C}$ satisfying positive degree $n \ge 1$ (`api.card`), non-vanishing unramified parameters (`api.nrm` : $z \ne 0$ for $z \in c(v)$, $v \notin S$), closure under complex conjugation `api.cj` ($c \mapsto \bar{c}$), and Rankin--Selberg pair-pole orthogonality (`PairGroupings.St_pole` and `St_sh`).
  - $\mathrm{Tm}(\Theta, S, a, b, m)$ ($m : \mathrm{Multiset}(\mathbb{R} \times \mathrm{Sys}\ k)$) means:
    1. every pair $(x_i, \rho_i) \in m$ has cuspidal second component ($\Theta.\mathrm{Cusp}(S, \rho_i)$); and
    2. at every unramified place $v \notin S$, the multiset tensor product $(a(v) \otimes b(v))$ equals $\biguplus_{(x_i, \rho_i) \in m} q_v^{x_i} \cdot \rho_i(v)$.
  - $\mathrm{ProdOff}(\Theta, S)$ asserts that for *any* two cuspidal systems $c_1, c_2$ ($\Theta.\mathrm{Cusp}(S, c_1)$, $\Theta.\mathrm{Cusp}(S, c_2)$), there exists an isobaric multiset $m' : \mathrm{Multiset}(\mathbb{R} \times \mathrm{Sys}\ k)$ satisfying $\mathrm{Tm}(\Theta, S, c_1, c_2, m')$.
  - *Comparison & precision flag:* Notice that `St_h0` is an **abstract axiomatic theorem over any $\Theta : \mathrm{CuspFormTheory}$ satisfying $\Theta.\mathrm{Ok}$ and $\mathrm{ProdOff}(\Theta, S)$**, not tied to a single concrete space of cusp forms! That polymorphism lets `AutomorphicForms.GeneralLinear` instantiate `St_h0` both on intermediate weak-transfer / soluble-tower Satake theories and on the final global cuspidal theory. Also note the asymmetry: the unit-circle hypothesis $\forall v \notin S,\ \forall z \in b(v),\ \|z\| = 1$ is required **only of $b$**, while $a$ satisfies nothing beyond $\Theta.\mathrm{Cusp}(S, a)$!

---

## 3. The main theorems

- **Theorem 3.1 (Cross-multiplicative cancellation inequality --- `GeneralLinearForms.Proofs₂.TemperedProductsLemma.mul_self_le_one_of_mul_le_of_mul_le`, `AutomorphicForms.GeneralLinear.Proofs.TemperedProducts.Main:11`).**
  For real numbers $A > 0$, $R > 0$, and $P \ge 0$, if $R \cdot P \le A$ and $A \cdot P \le R$, then $P^2 \le 1$.

- **Theorem 3.2 (Non-positivity of maximum isobaric shift against a tempered factor --- `GeneralLinearForms.Proofs₂.TemperedProductsLemma.up0`, `AutomorphicForms.GeneralLinear.Proofs.TemperedProducts.Main:21`).**
  Under `NumberFieldPlaces.St_q1`, `PairGroupings.MultisetTensorRulesAllFields`, `PairGroupings.St_pole`, and `PairGroupings.St_sh`, for any $\Theta : \mathrm{CuspFormTheory}$ with $\Theta.\mathrm{Ok}$, number field $k$, finite set $S \subset \mathrm{Pl}(k)$, cuspidal systems $a, b$ ($\Theta.\mathrm{Cusp}(S, a)$, $\Theta.\mathrm{Cusp}(S, b)$) with $\mathrm{ProdOff}(\Theta, S)$, $\mathrm{Tm}(\Theta, S, a, b, m)$, and $\|z\| = 1$ for all $v \notin S$ and $z \in b(v)$, every summand $x \in m$ satisfies $x.1 \le 0$.

- **Theorem 3.3 (Zero real shifts in tensor products with one tempered factor --- `GeneralLinearForms.Proofs₂.TemperedProductsLemma.main` at `AutomorphicForms.GeneralLinear.Proofs.TemperedProducts.Main:72` and `GeneralLinearForms.Main.Top.s_TemperedProducts_St_h0` at `AutomorphicForms.GeneralLinear.EveryPlace.Assembly:3212`).**
  `GeneralLinearForms.TemperedProducts.St_h0` holds unconditionally: under the hypotheses of `St_h0`, every $(x_i, \rho_i) \in m$ satisfies $x_i = 0$.

---

## 4. The proofs, worked through

We walk through the complete 79-line proof in `AutomorphicForms.GeneralLinear.Proofs.TemperedProducts.Main` step by step.

*Conceptual idea.* Why cannot the maximum shift $Y = \max_{(x_i, \rho_i) \in m} x_i$ in $a \otimes b = \boxplus \rho_i |\det|^{x_i}$ be strictly positive when $b$ is tempered ($|z| = 1$ on $b(v)$), even if $a$ and $\rho_i$ have huge unknown Satake parameters? Suppose $(Y, \rho) \in m$ achieves the maximum shift $Y$. Look at a single unramified prime $v \notin S$, and compare the **largest Satake parameter norms** $A := \max_{z \in a(v)} |z| > 0$ and $R := \max_{w \in \rho(v)} |w| > 0$:
- Since $q_v^Y \cdot \rho(v) \subseteq a(v) \otimes b(v)$ and every element of $b(v)$ has norm $1$, the maximal element $q_v^Y R$ of $q_v^Y \rho(v)$ must have the form $|z_1| \cdot |z_2| = |z_1| \cdot 1 \le A$, giving **$R \cdot q_v^Y \le A$**!
- Now use **Frobenius reciprocity / triple Rankin--Selberg pole associativity** on $(a \otimes b) \otimes \bar{\rho} = a \otimes (b \otimes \bar{\rho})$! Because $\rho |\det|^Y$ sits inside $a \otimes b$, tensoring with $\bar{\rho}$ produces a pole of shift $Y$ (from $\rho \otimes \bar{\rho}$). By associativity, $a \otimes (b \otimes \bar{\rho})$ must *also* produce that exact pole of shift $Y$, which forces $\bar{a} |\det|^Y$ (equivalently $a^\vee$) to appear with shift $Y$ inside $b \otimes \bar{\rho}$! Looking at the same place $v \notin S$, $q_v^Y \cdot \overline{a(v)} \subseteq b(v) \otimes \overline{\rho(v)}$, so the maximal element $q_v^Y A$ has the form $|w_1| \cdot |\overline{w_2}| = 1 \cdot |w_2| \le R$, giving **$A \cdot q_v^Y \le R$**!
Multiplying $R \cdot q_v^Y \le A$ and $A \cdot q_v^Y \le R$ cancels the unknown norms $A R > 0$ completely, leaving $q_v^{2 Y} \le 1$, hence $Y \le 0$!

*Step-by-step derivation in Lean (`TemperedProducts/Main.lean:11`--`77`):*
1. **Picking an unramified place $v \notin S$ and the top-shift summand $(Y, \rho) \in m$ (`Main:23`--`26`):** `Infinite.exists_notMem_finset S` (`:24`, from `hq : St_q1`) picks $v \notin S$ with $q_v > 1$. `PairGroupings.St_sh` (`hs` at `:26`) extracts a maximal-shift entry $(Y, \rho) \in m$ (`htop`, giving $\forall x \in m,\ x.1 \le Y$).
2. **Forming the dual-paired product $b \otimes \bar{\rho}$ and matching triple tensor products (`Main:27`--`37`):** By `api.cj`, $\bar{\rho} = \mathrm{cj}(\rho)$ satisfies $\Theta.\mathrm{Cusp}(S, \mathrm{cj}(\rho))$. Applying $\mathrm{ProdOff}(\Theta, S)$ to $(b, \bar{\rho})$ (`:29`) produces an isobaric decomposition $m_2$ satisfying $\mathrm{Tm}(\Theta, S, b, \mathrm{cj}(\rho), m_2)$. Using `MultisetTensorRulesAllFields` (`T.left`, `T.right`, `T.assoc` at `:37`), `two` (`:32`) establishes the triple-product equality `Two` between $((a \otimes b) \otimes \bar{\rho})$ (indexed by $(x.1, x.2, \bar{\rho})$ for $x \in m$) and $(a \otimes (b \otimes \bar{\rho}))$ (indexed by $(y.1, a, y.2)$ for $y \in m_2$).
3. **Matching the maximal-shift pole via `PairGroupings.St_pole` (`Main:38`--`43`):** Since $(Y, \rho, \bar{\rho})$ attains the maximal real shift $Y$ on the left side and pairs $\rho$ with its conjugate $\bar{\rho}$, `St_pole` (`hp` at `:38`) finds a summand $y = (y_1, \tau) \in m_2$ on the right side with **$y_1 = Y$** (`hxY`) and Satake equivalence $\tau(w) = \overline{a(w)}$ for all $w \notin S$ (`hxe`)!
4. **Comparing maximal Satake norms at $v$ (`Main:44`--`67`):**
   - Since `api.card` gives $\#(a(v)), \#(\rho(v)) > 0$, `Multiset.exists_max_image` (`:47`--`48`) selects $z_A \in a(v)$ maximizing $A = \|z_A\| > 0$ and $z_R \in \rho(v)$ maximizing $R = \|z_R\| > 0$ (`api.nrm` ensures $A, R > 0$).
   - From $\mathrm{Tm}(\Theta, S, a, b, m)$ at $v \notin S$, $q_v^Y z_R \in (a(v) \otimes b(v))$, so $q_v^Y z_R = z_1 z_2$ with $z_1 \in a(v)$ and $z_2 \in b(v)$ (`e1` at `:49`). Taking norms and using $\|z_2\| = 1$ (`h1 v hv z2 hz2`) yields $R \cdot q_v^Y = \|z_1\| \le A$ (`n1` at `:54`--`59`).
   - Since $\overline{z_A} \in \overline{a(v)} = y.2(v)$ (`hcA` at `:50`), $\mathrm{Tm}(\Theta, S, b, \mathrm{cj}(\rho), m_2)$ with $y.1 = Y$ gives $q_v^Y \overline{z_A} = w_1 \overline{w_2}$ with $w_1 \in b(v)$ and $w_2 \in \rho(v)$ (`e2` at `:51`). Taking norms and using $\|w_1\| = 1$ yields $A \cdot q_v^Y = \|w_2\| \le R$ (`n2` at `:55`--`60`).
   - Applying `mul_self_le_one_of_mul_le_of_mul_le` (`:61`--`62`) with $P = q_v^Y \ge 0$ gives $q_v^{2 Y} \le 1 = q_v^0$; since $q_v > 1$, $2 Y \le 0$, so $x.1 \le Y \le 0$ for every $x \in m$ (`up0` at `:63`--`67`).
5. **Symmetrizing by negated shifts (`Main:72`--`77`):** `NegatedShiftBounds.neg` (`Proofs.ShiftBounds.NegatedShifts`) constructs from $\mathrm{Tm}(\Theta, S, a, b, m)$ a valid shifted decomposition $\mathrm{Tm}(\Theta, S, a, b, m_{\mathrm{neg}})$ whose shifts are $-x.1$ for $x \in m$ (obtained via dual/conjugate parameter inversion, preserving $\|z\| = 1$ on $b(v)$!). Applying `up0` a second time to `m_neg` (`u2` at `:75`) gives $-x.1 \le 0$ alongside $x.1 \le 0$ (`u1` at `:74`), hence $x.1 = 0$!

---

## 5. What we learn

1. **Cancelling unknown Ramanujan deviations by cross-multiplying dual Frobenius-reciprocity inequalities at a single prime:** One might expect that ruling out non-unitary real shifts $q_v^{x_i}$ in an isobaric decomposition $a \otimes b = \boxplus \rho_i |\det|^{x_i}$ requires global $L^2$-unitarity or bounds on the Satake parameters of $a$ and $\rho_i$. `TemperedProductsLemma` shows that **purely algebraic associativity of $(a \otimes b) \otimes \bar{\rho} = a \otimes (b \otimes \bar{\rho})$ plus $\|z\| = 1$ on $b(v)$ at a single unramified prime $v$** cancels the maximal Satake moduli $A = \max|a(v)|$ and $R = \max|\rho(v)|$ against each other via $(R P)(A P) \le A R \implies P^2 \le 1$!
2. **Polymorphic `CuspFormTheory` axiomatization:** Formulating `St_h0` over an arbitrary $\Theta : \mathrm{CuspFormTheory}$ satisfying $\Theta.\mathrm{Ok}$ allows the exact same 79-line proof to apply to weak-lift / soluble-tower candidate Satake systems before global automorphy is established.

---

## 6. Human sources

- **Isobaric sums, Rankin--Selberg poles at $s = 1$, and Frobenius reciprocity for $\mathrm{GL}_n \times \mathrm{GL}_m$:**
  - Herve Jacquet and Joseph A. Shalika, *On Euler products and the classification of automorphic representations II*, American Journal of Mathematics **103** (1981), no. 4, 777--815 (uniqueness of isobaric decompositions and detection of cuspidal constituents via poles of partial Rankin--Selberg $L$-functions).
  - Robert P. Langlands, *On the notion of an automorphic representation. A supplement to the preceding paper*, in *Automorphic Forms, Representations and $L$-Functions* (Corvallis, 1977), Proc. Sympos. Pure Math., vol. 33, Part 1, American Mathematical Society, 1979, 203--207 (isobaric representations $\boxplus \rho_i |\det|^{x_i}$).
- **New/adapted proof techniques in `constantterm/gln`:**
  - `none found` in published human literature for the single-place extremal-modulus cross-cancellation argument `TemperedProductsLemma.up0` ($R q_v^Y \le A$ and $A q_v^Y \le R \implies q_v^{2 Y} \le 1$) proving vanishing of all real isobaric shifts in $a \otimes b$ when only $b$ is assumed tempered and $a$ has no unitarity/Ramanujan bound (searched: `"isobaric" "tensor product" "real shift" "one tempered" "Frobenius reciprocity"`, `"Rankin-Selberg" "isobaric sum" "exponents zero" "unit circle"`).

---
