# `AnabelianGeometry.ProPGrothendieckConjecture.FreeCase`

*Walkthrough written by `Gemini 4 Carbon at high effort`.*

## 1. What the topic builds and why

Despite the short folder name `FreeCase`, this topic (`5` files, `450` lines) is **not** about free pro-$p$ groups: the word "free" refers to `PrimeFreeCorrespondence` (`Part01:14`), i.e., characteristic-$0$ ("prime-free") algebraic correspondences between complete curves over $\overline{\mathbb{Q}}$ acting on $p$-adic first cohomology.

Specifically, `T533` bridges the Faltings--Tate torsion-endomorphism inputs (`FW.F1` for Galois semisimplicity and `FW.F2` for correspondence generation of the Galois commutant on $p^\infty$-torsion of Picard groups `FW.Pic`, imported from `T620 Words` and `T174 AbsoluteGenusZero`) to the $\mathbb{C}_p$-valued continuous pro-$p$ homomorphism spaces `CurveHomProduct p C` ($\bigoplus_{i=0}^{r-1} H^1_{\mathrm{et}}(C_i, \mathbb{C}_p)$) of finite families of complete curves $C_0, \dots, C_{r-1}$ over number fields. It proves two main bridges:
1. **`curveClassComplementsCommutants_of_pushforwards` (`Part04:121`):** Assuming compatible divisor pushforwards and Kummer identifications $H^1(C_i, \mathbb{Q}_p) / H^1(C_i, \mathbb{Z}_p) \xrightarrow{\sim} \operatorname{Pic}(C_i)[p^\infty]$ (`PushforwardsExistTorsionCompatible`), transports `FW.F1` and `FW.F2` from Picard torsion back to $\bigoplus_{i=0}^{r-1} \operatorname{PadicH1OfSubfield}(p, C_i)$ over $\mathbb{Q}_p$, proving that `ModelGaloisEndomorphisms p C J A` acts semisimply and its $\mathbb{Q}_p$-commutant is spanned by `CorrespondenceEndomorphisms p C` (`CurveClassComplementsCommutants`).
2. **`free_case_of_class_complements_commutants` (`Part03:83`):** Extends `CurveClassComplementsCommutants` from $\mathbb{Q}_p$-lattices fixed by a model stabilizer to arbitrary curve-permuting $\mathbb{C}_p$-representations $\rho : \Gamma \to \operatorname{End}_{\mathbb{C}_p}(\prod_{i=0}^{r-1} H^1(C_i, \mathbb{C}_p))$ over an open-image homomorphism $\pi : \Gamma \to G_K$ ($K$ a number field), establishing `AbsoluteGenusZero.SemisimpleAndTateProperty p` for every prime $p$.

In `out/MAP.md`, `T533` feeds `Results.AnabelianGeometry.section_conjecture_theorem` across `[SC 3/4, RL 8/12, Forms 0/6, ProP 5/14, Tower 14/21]`: it supplies the $\mathbb{C}_p$-base-changed Faltings--Tate semisimplicity and correspondence-commutant theorem imported by `T057` (`LemmasTwo`) and `T068` (`ReciprocityLaw`) to identify Galois-equivariant cohomology intertwiners (such as those produced by `T046`'s `M.LC`) with genuine algebraic correspondences between curves.

---

## 2. The definitions

- **`ModelGaloisEndomorphisms` and `CorrespondenceEndomorphisms`** (`AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part01:13`, `AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part01:14`):
  - Given $r$ complete curve subfields $C_0, \dots, C_{r-1} \le F$ over a field $k$, finite generating sets $J_i \subset F$ with $k(J_i) = C_i$, and a finite constant anchor set $A \subset k$, `ModelGaloisEndomorphisms p C J A` is the set of $\mathbb{Q}_p$-linear endomorphisms $M$ of $\prod_{i < r} \operatorname{PadicH1OfSubfield}(p, C_i)$ for which there exist $g \in \operatorname{RingAut}(k)$ fixing $A$ and constant-preserving automorphisms $a_i$ of $(k, F)$ over $g$ fixing $J_i$, stabilizing $C_i$, and transporting $(v_i)$ to $(M(v)_i)$ (`CarriesFunctionTo`).
  - `CorrespondenceEndomorphisms p C` is the set of $\mathbb{Q}_p$-endomorphisms $N$ induced by a `PrimeFreeCorrespondence` $c = (i, j, \alpha, N_c, f, h)$ (an open subgroup $N_c \le G_{C_j}$ and transfer homomorphism $f : N_c \to G_{C_i}$ intertwined with $\alpha$), acting by $0$ outside coordinate $j$ and by the finite coset trace
    $$(N v)_j(u) = \sum_{t \in G_{C_j} / N_c} v_i\bigl(f(t u t^{-1})\bigr) \quad (u \in N_c).$$
  - *Comparison with classical notions:* **Variant** of the arithmetic Galois action of $G_{K_0}$ ($K_0 = \mathbb{Q}(A)$ a field of definition of $(C_i, J_i)$) and the $\mathbb{Q}_p$-span of finite branched correspondence pullbacks/pushforwards $\operatorname{Corr}(C_i, C_j) \otimes \mathbb{Q}_p$ on $\bigoplus_i H^1_{\mathrm{et}}(C_i, \mathbb{Q}_p)$, formulated purely on continuous homomorphisms of $G_{C_i}$ without étale sheaves. Flag on folder name: `FreeCase` refers to `PrimeFreeCorrespondence`, not free pro-$p$ groups.

- **$\mathtt{HasStableComplements}_2$, `CurveClassComplementsCommutants`, and `PushforwardsExistTorsionCompatible`** (`AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part05:7`, `AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part01:16`, `AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part01:19`):
  - $\mathtt{HasStableComplements}_2\;G$ ($G \subset \operatorname{End}_K(V)$) requires every $G$-invariant $K$-subspace $W \le V$ to admit a $G$-invariant direct-sum complement $W'$ (`IsCompl W W'`).
  - `CurveClassComplementsCommutants` asserts that for every prime $p$, algebraic closure $k$ of $\mathbb{Q}$, algebraically closed extension $F / k$, and complete curves $C_i = k(J_i) \le F$ (`Cv (C i) empty`), `ModelGaloisEndomorphisms p C J A` satisfies $\mathtt{HasStableComplements}_2$ and every $N \in \operatorname{End}_{\mathbb{Q}_p}(\prod_i \operatorname{PadicH1OfSubfield}(p, C_i))$ commuting with `ModelGaloisEndomorphisms p C J A` lies in $\operatorname{span}_{\mathbb{Q}_p}(\operatorname{CorrespondenceEndomorphisms}(p, C))$.
  - `PushforwardsExistTorsionCompatible` asserts (for $\operatorname{char}(k) = 0$, $k = \overline{k}$ embedding into $\overline{\mathbb{Q}}_p$) the existence of place-comap divisor pushforwards `Up` (`Part01:18`) on `FW.Pic k`, together with additive maps $b_C : \operatorname{PadicH1OfSubfield}(p, C) \to \operatorname{FW.Pic}(k, C)$ and a multiplier $\chi : \operatorname{RingAut}(k) \to \mathbb{Q}_p^\times$ such that $b_C$ surjects onto $\operatorname{FW.Pic}(k, C)[p^\infty]$ with kernel an integral $\mathbb{Z}_p^w$-unit-ball lattice, transforms by $\chi(a_2)$ under constant-preserving automorphisms, and satisfies $U(b_X(v')) = d \cdot b_C(v)$ ($d \neq 0$) along finite curve embeddings $e : C \hookrightarrow X$.
  - *Comparison with classical notions:* **Same** as Faltings's 1983 semisimplicity and Tate isogeny theorem for products of Jacobians of curves over number fields, coupled via the Kummer exact sequence $H^1(C, \mathbb{Q}_p) / H^1(C, \mathbb{Z}_p) \cong \operatorname{Pic}^0(C)[p^\infty](-1)$.

---

## 3. The main theorems

- **`hasStableComplements_iff_isSemisimpleRing`, `commutant_baseChange_mem_span`, and `hasStableComplements_of_finite_index`** (`AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part05:9`, `AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part05:48`, `AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part05:61`):
  1. For any finite-dimensional $K$-vector space $W$ with basis $\beta$ and subset $G \subset M_n(K)$, $\mathtt{HasStableComplements}_2(\operatorname{toLin}_\beta(G)) \iff \operatorname{IsSemisimpleRing}(K[G])$.
  2. In characteristic $0$, along any scalar-extension basis map $u : V \to W$ from $k$ to an extension field $K$, $\mathtt{HasStableComplements}_2$ is preserved under base change (`cm_baseChange`, line `22`), and the $K$-commutant of the base-changed operator family is spanned over $K$ by base-changed operators from the $k$-commutant.
  3. In characteristic $0$, if $\Delta \le \Gamma$ has finite index and $\rho(\Delta)$ satisfies $\mathtt{HasStableComplements}_2$, then $\rho(\Gamma)$ satisfies $\mathtt{HasStableComplements}_2$.

- **`curveClassComplementsCommutants_of_pushforwards`** (`AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part04:121`):
  Assuming `PushforwardsExistTorsionCompatible`, `FW.F1`, and `FW.F2`, `CurveClassComplementsCommutants` holds for all primes $p$ and all finite tuples of complete curves over $\overline{\mathbb{Q}}$.

- **`free_case_of_class_complements_commutants`** (`AnabelianGeometry.ProPGrothendieckConjecture.FreeCase.Part03:83`):
  Assuming `CurveClassComplementsCommutants`, `AbsoluteGenusZero.SemisimpleAndTateProperty p` holds for every prime $p$: for any number field $K$, algebraic closure $\Omega / K$, curve family $C_0, \dots, C_{r-1} \le F$ over $\Omega$, continuous open-image homomorphism $\pi : \Gamma \to \operatorname{Gal}(\Omega/K)$, and continuous curve-permuting representation $\rho : \Gamma \to \operatorname{End}_{\mathbb{C}_p}(\operatorname{CurveHomProduct}(p, C))$, $\rho(\Gamma)$ has stable complements and its $\mathbb{C}_p$-commutant lies in $\operatorname{span}_{\mathbb{C}_p}(\operatorname{CurveCorrespondenceOperators}(p, C))$.

---

## 4. The proofs, worked through

### 4.1 Proof of `curveClassComplementsCommutants_of_pushforwards` (`Part04:121`--`188`)

*Step-by-step derivation from Lean.*
1. **Identifying $\bigoplus_i H^1(C_i, \mathbb{Q}_p) / (\text{integral lattice})$ with $p^\infty$-Picard torsion (`Part04:121`--`144`):** Using `ku : PushforwardsExistTorsionCompatible`, `Part04` restricts each $b_{C_i}$ to the $p$-primary torsion subgroup `FW.To k (C i)` (`beta`, line `130`), packages the curve tuple into `X : FW.Fam k`, and sums the coordinate equivalences $(\mathbb{Q}_p)^{w_i} \simeq \operatorname{PadicH1OfSubfield}(p, C_i)$ into a single $\mathbb{Q}_p$-linear isomorphism $E : \mathbb{Q}_p^n \xrightarrow{\sim} \prod_{i < r} \operatorname{PadicH1OfSubfield}(p, C_i)$ such that $B = (\beta_{C_i}) \circ E : \mathbb{Q}_p^n \to X.T$ surjects onto $X.T = \prod_i \operatorname{Pic}(C_i)[p^\infty]$ with kernel $\mathbb{Z}_p^n$ (`bs : FW.Fam.Bs B`, line `138`). Because any nonzero $v \in \mathbb{Q}_p^n$ can be scaled outside $\mathbb{Z}_p^n$ by $(p \cdot v_i)^{-1}$, two $\mathbb{Q}_p$-endomorphisms inducing the same map on $B$ are equal (`cn`, line `141`).
2. **Matching `ModelGaloisEndomorphisms` with torsion Galois operators `X.Ga` (`Part04:145`--`167`):** For any $M \in \operatorname{ModelGaloisEndomorphisms}(p, C, J, A)$ over $g \in \operatorname{RingAut}(k)$, the twisted conjugate $\chi(g) \cdot E^{-1} M E$ lifts a torsion Galois operator $u$ satisfying `X.Ga g u` (`g2`, line `161`), and conversely every `X.Ga g u` comes from such an $M \in \operatorname{ModelGaloisEndomorphisms}$ (`g1`, line `149`, extending field automorphisms $s_i \in \operatorname{RingAut}(C_i)$ to $F$ via $\mathtt{exists\_ringAut\_extending}_2$ at line `38`).
3. **Semisimplicity and correspondence lifting (`Part04:168`--`188`):**
   - Since multiplication by the nonzero scalar $\chi(g) \in \mathbb{Q}_p^\times$ preserves invariant subspaces, `FW.F1` immediately supplies a Galois-stable complement $W'$ to $E^{-1}(W)$, proving $\mathtt{HasStableComplements}_2$ (lines `169`--`175`).
   - For $N$ in the commutant of `ModelGaloisEndomorphisms`, $E^{-1} N E$ commutes with all torsion Galois operators, so `FW.F2` expresses $E^{-1} N E$ in the $\mathbb{Q}_p$-span of torsion correspondence operators `FW.Co psi` (line `176`). For each matrix entry $\psi : \operatorname{To}(C_i) \to \operatorname{To}(C_j)$ satisfying `FW.Co psi` (given by a common finite curve cover $L$ with embeddings $a : C_i \hookrightarrow L$ and $c_t : C_j \hookrightarrow L$), `exists_mem_span_correspondenceEndomorphisms` (line `95`) embeds $L$ into $F$ over $C_i$ (`X`), constructs open-subgroup coset transfers via `exists_correspondence_pushforward_transfer` (line `52`, dividing by $(c / \sum_t d_t) \in \mathbb{Q}_p$ via `map_div_smul_eq_of_nsmul_eq` at line `21`), and matches $b_{C_j}(T_{i,j}(v)_j) = \psi(b_{C_i}(v_i))$. By `cn`, $N = \sum_{i, j} T_{i, j} \in \operatorname{span}_{\mathbb{Q}_p}(\operatorname{CorrespondenceEndomorphisms}(p, C))$.

### 4.2 Scalar extension $\mathbb{Q}_p \to \mathbb{C}_p$ and finite-index descent (`Part05:9`--`80`, `Part03:83`--`141`)

1. **Separable semisimplicity and Maschke averaging (`Part05:22`--`80`):**
   - In `cm_baseChange` (line `22`), if $A_k = k[G] \subset M_n(k)$ is semisimple ($\operatorname{char}(k) = 0$) and $x$ lies in the Jacobson radical of $A_K = K[G]$, then $y \cdot x$ is nilpotent in $M_n(K)$ for all $y \in A_k$, so $\operatorname{tr}(y \cdot f(x)) = f(\operatorname{tr}(y \cdot x)) = 0$ for every $k$-linear functional $f : K \to k$. Because every principal left ideal of the semisimple ring $A_k$ is generated by an idempotent $e = y \cdot f(x)$ whose matrix trace vanishes if and only if $e = 0$ (`IsIdempotentElem.trace_eq_zero_iff`), $f(x) = 0$ for all $f$, hence $x = 0$!
   - In `mem_span_commutant_baseChange` (line `39`), expanding $x \in M_n(K)$ in a $k$-vector-space basis of $K$ expresses any matrix commuting with $G$ over $K$ as a $K$-linear combination of coordinate projections $x.\mathrm{map}(b.\mathrm{coord}(t)) \in M_n(k)$ commuting with $G$.
   - In `hasStableComplements_of_finite_index` (line `61`), given a $\Delta$-equivariant projection $P : V \to W$, averaging $Q = [\Gamma : \Delta]^{-1} \sum_{t \in \Gamma / \Delta} \rho(t) P \rho(t)^{-1}$ produces a $\Gamma$-equivariant projection onto $W$ ($\operatorname{char}(K) = 0$), so $\ker Q$ is a $\Gamma$-stable complement.
2. **Assembling `SemisimpleAndTateProperty p` (`Part03:83`--`141`):**
   - Given $\rho : \Gamma \to \operatorname{End}_{\mathbb{C}_p}(\operatorname{CurveHomProduct}(p, C))$, continuity at $1 \in \Gamma$ yields an open normal subgroup $N \trianglelefteq \Gamma$ on which the curve-permutation $\sigma(e) = 1$ is trivial and all curve generators $J_i$ are fixed (`sy`, line `99`). Openness of $\pi(\Gamma) \le G_K$ yields a finite constant set $A \subset \Omega$ such that every $g \in G_K$ fixing $A$ and a primitive generator $\theta$ of $K / \mathbb{Q}$ lifts to $N$, defining the finite-index subgroup $\Delta = N \cap \pi^{-1}(\operatorname{Fix}(A)) \le \Gamma$ (line `97`).
   - `sp` (line `103`) proves that the $\mathbb{Q}_p$-lattice $u : \prod_i \operatorname{PadicH1OfSubfield}(p, C_i) \to \operatorname{CurveHomProduct}(p, C)$ spans `CurveHomProduct p C` over $\mathbb{C}_p$, and `e1`, `e2` (lines `110`, `121`) identify the $\Delta$-action on the $\mathbb{Q}_p$-subspace with `ModelGaloisEndomorphisms p C J (insert theta A)`.
   - Applying `CurveClassComplementsCommutants` (`fq`), `commutant_baseChange_mem_span` (`s1, s2, s3`), `hasStableComplements_of_finite_index` (from $\Delta$ to $\Gamma$), and `exists_end_of_correspondence` (line `18`, extending each `PrimeFreeCorrespondence` to $\mathbb{C}_p$-valued homomorphisms) concludes both stable complements and correspondence-span membership for $\rho(\Gamma)$.

---

## 5. What we learn

1. **Trace-idempotent Jacobson-radical vanishing gives a 15-line proof of separable base-change of semisimplicity (`cm_baseChange`).** Rather than invoking Bourbaki's tensor-product algebra machinery for $A_k \otimes_k K$, `Part05:22` works directly inside $M_n(K)$: applying $k$-linear dual functionals $f : K \to k$ maps any radical element of $K[G]$ into an element of $k[G]$ orthogonal under matrix trace to all of $k[G]$, whose generated ideal in the semisimple ring $k[G]$ is spanned by a trace-zero idempotent and therefore vanishes.
2. **Finite-index curve permutations disappear automatically from the Tate commutant.** Even when $\Gamma$ permutes the components $C_0, \dots, C_{r-1}$, any operator $B$ commuting with $\rho(\Gamma)$ already commutes with the finite-index component-fixing subgroup $\Delta \le \Gamma$, and off-diagonal correspondence operators $H^1(C_i) \to H^1(C_j)$ are already present in `CurveClassComplementsCommutants` over $\Delta$ (`exists_mem_span_correspondenceEndomorphisms`), while semisimplicity lifts from $\Delta$ to $\Gamma$ by coset projection averaging!

---

## 6. Human sources

- G. Faltings, *Endlichkeitssatze fur abelsche Varietaten uber Zahlkorpern*, Inventiones Mathematicae 73 (1983), no. 3, pp. 349--366, DOI `10.1007/BF01388432` (Satz 3 and Satz 4, pp. 350, 362--364, semisimplicity of $V_\ell(A)$ and $\operatorname{End}_{G_K}(V_\ell(A)) \cong \operatorname{End}_K(A) \otimes \mathbb{Q}_\ell$).
- J. Tate, *Endomorphisms of abelian varieties over finite fields*, Inventiones Mathematicae 2 (1966), pp. 134--144, DOI `10.1007/BF01404549` (formulation of the $\ell$-adic Tate homomorphisms conjecture and $p$-divisible group / Tate-module equivalence).
- N. Bourbaki, *Elements of Mathematics: Algebra, Chapter 8: Modules and Rings over Semisimple Rings*, Springer, Berlin, 2012, ISBN `978-3-540-35315-7` (Section 13, preservation of semisimplicity under characteristic-$0$ field extensions).

Faltings (1983) and Tate (1966) are the classical sources for semisimplicity and correspondence generation of the Galois commutant on $\bigoplus_i H^1_{\mathrm{et}}(C_i, \mathbb{Q}_p)$ over number fields (supplied here as the inputs `FW.F1` and `FW.F2` on Picard torsion and transported to $\mathbb{C}_p$-valued pro-$p$ continuous homomorphisms across curve-permuting actions).

---
