# T520: `ArtinConjecture.AllFields.Selmer`

*Written by `Gemini 4 Carbon at high effort` (`w01`, Phase 2 proof walkthrough).*

## 1. What the topic builds and why

`ArtinConjecture.AllFields.Selmer` (`6` files, `670` lines, `43` declarations) proves four foundational Poitou--Tate and Greenberg--Wiles Galois-cohomology theorems over totally complex limit number fields $K \le \mathbb{G}_p$:
1. The explicit tame commutator formula $\operatorname{inv}_w(c) = u \cdot (c(\tau, \varphi) - c(\varphi, \tau))$ ($u \in \mathbb{Z}_p^\times$) for the local Tate invariant of $2$-cocycles at marked deep primes $\langle w, \tau, \varphi \rangle$ (`RamifiedPrimes`, `Statements:16`);
2. Quantitative scalar annihilation of global $2$-cocycle lifting obstructions $k \cdot [c] = 0$ (matching prescribed local $1$-cochain splittings modulo $L_i$) whenever $k \in \mathbb{N}$ annihilates the dual Selmer group $H^1_{\mathcal{L}^\perp}(K_S/K, \rho')$ (`Obstruction.{FiniteModules,GreenbergWiles,Main}`, `Statements:20`);
3. Invariance of Selmer $1$-cocycle spaces when adjoining an auxiliary marked deep prime $w \notin S$ with $\det(I - \rho(\varphi)) \neq 0$ (`AuxiliaryPrime`, `Statements:36`);
4. Removal of ramification at an auxiliary prime $w \notin S$ for dual Tate $1$-cocycles orthogonal to a Frobenius-nonvanishing level-$S$ cocycle (`AuxiliaryPrime`, `Statements:40`).

Within `out/MAP.md` (`MAP_3.md`, `ArtinConjecture` group), `T520` builds on `T146` (`SolubleLayers.SelmerGroups` -- Poitou--Tate duality on limit fields) and directly serves the Galois lifting, patching, and deformation modules in `ArtinConjecture.AllFields` (`T193` `GaloisPoints`, `T232` `Lifts`, `T011` `EveryField` -- Exit EF), feeding `23` of the `29` `Results.*` theorems (`18` of `26` non-alias theorems by import closure, including `Results.artin_L_entire`, `Results.galois_to_automorphic`, `Results.automorphic_to_galois`, and `Results.functoriality_all_representations`).

---

## 2. The definitions

- **Finite $S$-Unramified $p^n$-Torsion Modules `SelmerObstruction.Good`** (`ArtinConjecture.AllFields.Selmer.Obstruction.FiniteModules:9`):
  For $p^n$ and place set $S$, `Good n S rho` packages a smooth representation $\rho$ of $K.\mathrm{toSubgroup}$ on a finite $p^n$-torsion abelian group $M$ (`p^n \cdot m = 0`) that acts trivially on inertia $w.I$ at all places $w \notin S$.
  *Comparison with classical notion:* Standard finite discrete $p$-primary $\operatorname{Gal}(K_S / K)$-module in Greenberg--Wiles Selmer theory, closed under finite products (`Good.prod`, `line 19`), equivariant quotients (`Good.coker`, `line 31`), and finite-quotient $2$-cocycle effacement (`Good.efface`, `line 42`).

- **Framed Selmer Cocycles `FramedSelmerCocycles` and Dual Orthogonal Complement `Orth`** (`ArtinConjecture.AllFields.Selmer.Obstruction.GreenbergWiles:26`, `ArtinConjecture.AllFields.Selmer.Obstruction.GreenbergWiles:33`):
  Given representatives $v : \sigma \to \mathtt{Place}(p)$ of $S$ and an additive family of local $1$-cocycles $l : \Lambda \to \sigma \to K \to M$ ($l(x, i) \in Z^1(D_{v_i}, \rho)$):
  - `FramedSelmerCocycles S v rho l` (`line 26`) is the subgroup of triples $(h, m, x) \in Z^1_S(K, \rho) \times (\sigma \to M) \times \Lambda$ satisfying $h(g) = l(x, i)(g) + (\rho(g) m_i - m_i)$ for all $g \in D_{v_i}$;
  - `Orth S v rho' B l` (`line 33`) is the dual Selmer cocycle set $\{y \in Z^1_S(K, \rho') : \forall x \in \Lambda,\; \sum_{i \in \sigma} \operatorname{pair}_{v_i}(B, l(x, i), y) = 0\}$.

- **Universal Deep-Prime Tate Unit `deepUnit`** (`ArtinConjecture.AllFields.Selmer.RamifiedPrimes:90`):
  At a marked deep prime $q = \langle w, \tau, \varphi \rangle$ of $K$ (where $\tau \in I_w$ is the tame inertia generator and $\varphi \in D_w$ is the Frobenius lift, commuting in the deep quotient because $q_w \equiv 1$ on the $p$-primary twist!), `deepUnit K q : \mathbb{Z}_p^\times` is the canonical $p$-adic unit scaling $(c(\tau, \varphi) - c(\varphi, \tau))$ to $\operatorname{Dual.inv}_w(c)$, satisfying $\operatorname{deepUnit}(K, q) \cdot w.\mathrm{tame}(\tau) = 1$ whenever $w.I \le K$ (`deepUnit_mul_tame`, `line 106`).

---

## 3. The main theorems

1. **Tame Commutator Formula for the Local Tate Invariant and Local Cup Pairing (`inv_deep` and `tate_pair_deep`)** (`ArtinConjecture.AllFields.Selmer.Statements:16`, `ArtinConjecture.AllFields.Selmer.RamifiedPrimes:160`):
   - (`inv_deep`, `Statements:16`; `RamifiedPrimes:65`): If `Marked.IsDeep <w, tau, phi> K`, there exists $u \in \mathbb{Z}_p^\times$ such that for every twist representation $\alpha$ (`IsTwist alpha`) and local $2$-cocycle $c \in Z^2(D_w, \alpha)$,
     $$\operatorname{Dual.inv}_w(c) \;=\; u \cdot \bigl(c(\tau, \varphi) - c(\varphi, \tau)\bigr).$$
   - (`tate_pair_deep`, `RamifiedPrimes:160`; `dual_pair_deep`, `line 114`): For Tate-dual representations $(r, r')$ over a CNL $\mathbb{Z}_p$-algebra $A$ and local $1$-cocycles $h, h'$,
     $$\operatorname{Tate.pair}_A(h, h') \;=\; \psi\bigl(\operatorname{deepUnit}(K, q)\bigr) \cdot \Bigl(\langle h(\tau),\, r'(\tau) h'(\varphi) \rangle - \langle h(\varphi),\, r'(\varphi) h'(\tau) \rangle\Bigr).$$

2. **Greenberg--Wiles Framed-Selmer Formula and Dual-Annihilator $2$-Cocycle Obstruction Killing (`greenbergWiles_card_framedSelmerCocycles` and `smul_obstruction`)** (`ArtinConjecture.AllFields.Selmer.Obstruction.GreenbergWiles:42`, `ArtinConjecture.AllFields.Selmer.Statements:20`):
   - (`greenbergWiles_card_framedSelmerCocycles`, `GreenbergWiles:42`): Over a totally complex limit field $K$ (`TotallyComplex K.toSubgroup`), for finite dual modules $(\rho, \rho', B)$ with $\rho$ unramified outside $S$ and finite local-condition parameter group $\Lambda$,
     $$\bigl|\operatorname{FramedSelmerCocycles}(S, v, \rho, l)\bigr| \cdot |M|^{\sum_{i \in \sigma} \operatorname{pDeg}_K(v_i)} \;=\; |M|^{[K:\mathbb{Q}]/2} \cdot |\Lambda| \cdot \bigl|\operatorname{Orth}(S, v, \rho', B, l)\bigr|.$$
   - (`smul_obstruction`, `Statements:20`; `Obstruction.Main:41`): If $B^1(D_{v_i}, \rho) \le L_i \le Z^1(D_{v_i}, \rho)$ and $k \in \mathbb{N}$ annihilates the dual Selmer quotient ($\forall y \in Z^1_S(\rho'),\; y \perp L \implies k \cdot y \in B^1(K, \rho')$), then for *every* global $2$-cocycle $c \in Z^2(K, \rho)$ unramified outside $S$ that splits locally on $D_{v_i}$ as $d t_i$, there exists a global $S$-unramified smooth $1$-cochain $u : K \to M$ such that $k \cdot c = d u$ globally *and* $k \cdot t_i - u|_{D_{v_i}} \in L_i$ for all $i \in \sigma$!

3. **Auxiliary-Prime Selmer Invariance and Dual Unramifiedness by Orthogonality (`selmerCocyclesTrivialOn_add` and `unram_of_orth`)** (`ArtinConjecture.AllFields.Selmer.Statements:36`, `ArtinConjecture.AllFields.Selmer.Statements:40`):
   - (`selmerCocyclesTrivialOn_add`): At any marked deep prime $\langle w, \tau, \varphi \rangle$ ($w \notin S$) where $\det(I - \rho(\varphi)) \neq 0$, adjoining $w$ neither enlarges $Z^1_S$ nor changes local trivialization conditions:
     $$\rho.\operatorname{selmerCocyclesTrivialOn}_A(S \cup \{w\}, Z) \;=\; \rho.\operatorname{selmerCocyclesTrivialOn}_A(S \cup \{w\}, Z \cup \{w\}) \;=\; \rho.\operatorname{selmerCocyclesTrivialOn}_A(S, Z).$$
   - (`unram_of_orth`): If $h \in Z^1_S(\rho)$ satisfies $\ell \cdot h(\varphi) \neq 0$ for a rank-$1$ Frobenius functional $\ell$ (`IsLineMat 1 (rho phi) ell 0 0`) and $y \in Z^1_{S \cup \{w\}}(\rho^{\mathrm{tate}})$ is orthogonal to $h$ across $S$ ($\sum_{i \in \sigma} \operatorname{pair}_{v_i}(h, y) = 0$), then $y$ is unramified at $w$ ($y \in Z^1_S(\rho^{\mathrm{tate}})$).

---

## 4. The proofs, worked through

### Proof 1: Tame Commutator Formula at Deep Primes (`RamifiedPrimes`) and Auxiliary-Prime Orthogonality (`AuxiliaryPrime`)

*Step-by-step derivation:*
1. **Why $\operatorname{inv}_w(c)$ depends only on $c(\tau, \varphi) - c(\varphi, \tau)$ (`RamifiedPrimes:17-87`):** At a deep prime $w$ of $K$, the cyclotomic character $\varepsilon_p$ is trivial on $D_w \cap K$ (`hw.2`), so every twist representation $\alpha$ acts *trivially* on $D_w \cap K$ (`triv`, `lines 17-20`), and $\tau, \varphi$ commute in the deep local group (`hq.deep.commute`, `line 28`)! Consequently, for any coboundary $d u(a, b) = u(b) - u(a b) + u(a)$, $d u(\tau, \varphi) - d u(\varphi, \tau) = u(\varphi\tau) - u(\tau\varphi) = 0$, so `comm_eq` (`lines 21-30`) proves that $c(\tau, \varphi) - c(\varphi, \tau)$ depends only on the cohomology class $\operatorname{Dual.inv}_w(c) \in H^2(D_w, \alpha)$! Using coordinates $f : \operatorname{LG}(K, w) \to \mathbb{Z}_p^2$ sending $\tau \mapsto (1, 0)$ and $\varphi \mapsto (0, 1)$, `exists_cup` (`lines 36-58`) builds a compatible system of bilinear $2$-cocycles $e(a, b) = f_1(a) f_2(b) \in \mathbb{Z}_p$ with $e(\tau, \varphi) - e(\varphi, \tau) = 1 \cdot 1 - 0 = 1$. Taking the projective limit $u := \varprojlim_n \operatorname{inv}_w(e \bmod p^n) \in \mathbb{Z}_p$ (`exists_padic`, `lines 59-71`) and comparing $e$ against a surjectivity witness $d_n$ with $\operatorname{inv}_w(d_n) = 1$ gives $u \cdot (d_n(\tau, \varphi) - d_n(\varphi, \tau)) \equiv 1 \pmod{p^n}$ for all $n$ (`one`, `line 76`), so $u \in \mathbb{Z}_p^\times$ and $\operatorname{inv}_w(c) = u(c(\tau, \varphi) - c(\varphi, \tau))$ (`lines 79-86`).
2. **Auxiliary-prime Selmer invariance and `unram_of_orth` (`AuxiliaryPrime:28-91`):** Since $w \notin S$, $\rho(\tau) = I$, so the tame relation $\varphi \tau \varphi^{-1} = \tau^{q_w}$ with $q_w \equiv 1 \pmod{\mathfrak{m}_A}$ forces $\rho(\varphi) h(\tau) = h(\tau)$ for any cocycle $h$ (`fixed_tau`, `lines 28-33`). If $\det(I - \rho(\varphi)) \neq 0$, then $h(\tau) = 0$ (`cocycles_add`, `lines 42-45`) and $(I - \rho(\varphi))x = -h(\varphi)$ is solvable (`mem_trivialOn`, `lines 47-55`), proving `selmerCocyclesTrivialOn_add`. In `unram_of_orth` (`lines 65-91`), Poitou--Tate global reciprocity over $S \cup \{w\}$ (`Tate.sum_pair`, `line 73`) plus $\sum_{i \in \sigma} \operatorname{pair}_{v_i}(h, y) = 0$ forces $\operatorname{pair}_w(h, y) = 0$ (`h0`, `line 72`). By the deep commutator pairing formula (`pair_deep`, `lines 77-82`) and $h(\tau) = 0$, this reduces to $0 = h(\varphi) \cdot (\rho^{\mathrm{tate}}(\varphi) y(\tau)) = h(\varphi) \cdot y(\tau)$! Because $y(\tau)$ is fixed by $\rho^{\mathrm{tate}}(\varphi)$ (`fix`), the rank-$1$ fixed-line hypothesis `IsLineMat 1 (rho phi) ell 0 0` forces $y(\tau) = c \cdot \ell$ (`eq_smul_of_fixed`, `line 88`), so $0 = c (\ell \cdot h(\varphi))$ and $\ell \cdot h(\varphi) \neq 0 \implies c = 0 \implies y(\tau) = 0 \implies y \in Z^1_S(\rho^{\mathrm{tate}})$ (`lines 89-90`).

---

### Proof 2: Effacement + Pushout + Greenberg--Wiles Counting Kills $k \cdot [c]$ (`FiniteModules`, `GreenbergWiles`, `Obstruction.Main`)

*Conceptual idea.* In integral/finite-ring deformation lifting ($R / \mathfrak{m}^n$, where coefficients are *not* a field!), the dual Selmer group $H^1_{\mathcal{L}^\perp}(\rho')$ need not vanish on the nose -- often one only has a scalar $k = p^e$ annihilating $H^1_{\mathcal{L}^\perp}(\rho')$. How do you deduce that $k$ kills a $2$-cocycle lifting obstruction $(c, \{t_i\})$ while preserving the local Selmer conditions $L_i$? `Obstruction.Main:41-121` executes a clean pushout argument:
1. **Efface $c$ into a finite coinduced module (`Good.efface`, `FiniteModules:42-90`):** Because $M$ is finite and $c$ is smooth and $S$-unramified, $F(a) = (\rho(a), c(a, \cdot), c(\cdot, a))$ factors through a *finite* quotient $\varphi : K \twoheadrightarrow \Delta$ trivial on inertia outside $S$. Setting $I := (\Delta \to M)$, $j(m)(x) := \rho(s(x)) m$ splits via $r(f) = f(1)$ and effaces $j \circ c = d u_0$ globally with $u_0(a)(x) := c(s(x), a)$ (`lines 78-89`)!
2. **Form the $k$-pushout extension $0 \to M \xrightarrow{\iota} W \xrightarrow{\pi} Q \to 0$ (`Obstruction.Main:53-68`):** Take $W := (M \oplus I) / \{(-k \cdot m,\, j(m)) : m \in M\}$. Because $r \circ j = \mathrm{id}_M$, $\iota : M \hookrightarrow W$ is *injective* (`lines 60-64`), and in $W$ we have $q(j(m)) = \iota(k \cdot m)$, so $\iota(k \cdot c) = q(j(c)) = d(q \circ u_0)$! Thus $\bar{h} := \pi \circ q \circ u_0 \in Z^1_S(K, Q)$ is a global $1$-cocycle on $Q = W / \iota(M)$ (`zh`, `lines 81-85`), and on $D_{v_i}$ it equals $\pi(q(u_0 - j \circ t_i))$.
3. **Lift $\bar{h} \in Z^1_S(Q)$ to $H \in Z^1_S(W)$ via Greenberg--Wiles cardinality comparison (`GreenbergWiles:42-146`, `Obstruction.Main:86-120`):** Using $k \cdot y \in B^1(K, \rho')$ for every $y \in \operatorname{Orth}(l)$, write $k \cdot y = d m'$ and define the coboundary $d(g) := \xi'(g)(B'(m', r(\cdot))) - B'(m', r(\cdot)) \in B^1(K, \xi')$; on $j(m)$, $d(g)(j(m)) = B'(k \cdot m, y(g))$ (`hd`, `Main:90-99`), so the pushout universal property `univ` glues $(B'(\cdot, y), d)$ into a dual cocycle $Y \in Z^1_S(\tau')$ orthogonal to $\mu_s = q(u_0 - j \circ t_i)$ (`lines 100-112`)! Feeding this injection `Orth(M) * Orth(Q) <= Orth(W)` (`o`, `GreenbergWiles:96`) into the multiplicative Greenberg--Wiles framed-Selmer cardinality formula (`greenbergWiles_card_framedSelmerCocycles`, `GreenbergWiles:42`, where $|W| = |M| \cdot |Q|$ cancels on both sides!) forces $|\mathrm{Fr}(M)| \cdot |\mathrm{Fr}(Q)| \le |\mathrm{Fr}(W)|$, which combined with $|\ker(\mathrm{Fr}(W) \to \mathrm{Fr}(Q))| \le |\mathrm{Fr}(M)|$ forces **surjectivity** $\mathrm{Fr}(W) \twoheadrightarrow \mathrm{Fr}(Q)$ (`GreenbergWiles:115-143`)! Lifting $\bar{h}$ to $H \in Z^1_S(W)$ and pulling back $q \circ u_0 - H \in \ker \pi = \operatorname{im} \iota$ produces $U : K \to M$ with $d U = k \cdot c$ and $k \cdot t_i - U \in L_i$ (`Main:114-120`).

---

## 5. What we learn

1. **Cardinality-pigeonhole lifting of $k$-multiplied $2$-cocycle obstructions without $H^2$ dual groups (`GreenbergWiles.exists_lift` + `Obstruction.Main.smul_obstruction`).** Standard textbook proofs that $\operatorname{Ann}(H^1_{\mathcal{L}^\perp}(\rho'))$ annihilates $H^2_{\mathcal{L}}(\rho)$ build the full Poitou--Tate $9$-term exact sequence on $H^2$ with local conditions. Instead, `T520` effaces $c$ into a finite permutation module $\Delta \to M$, pushes out along $(-k, j)$, and applies the $H^1$-only Greenberg--Wiles cardinality formula to $0 \to M \to W \to Q \to 0$: an injection $\operatorname{Orth}(M) \times \operatorname{Orth}(Q) \hookrightarrow \operatorname{Orth}(W)$ flips via Euler characteristics into $|\mathrm{Fr}(M)||\mathrm{Fr}(Q)| \le |\mathrm{Fr}(W)|$, forcing surjectivity $\mathrm{Fr}(W) \twoheadrightarrow \mathrm{Fr}(Q)$ by finite-set pigeonhole!
2. **Projective-limit bilinear cup witness pins the tame local Tate invariant in one step (`RamifiedPrimes:36-87`).** Rather than computing corestriction/inflation through towers of local Brauer groups, `exists_cup` writes down $e(a, b) = f_1(a) f_2(b) \in \mathbb{Z}_p$ directly in tame $(\tau, \varphi)$ coordinates where $e(\tau, \varphi) - e(\varphi, \tau) = 1$, proving invertibility of $u = \varprojlim \operatorname{inv}_w(e \bmod p^n) \in \mathbb{Z}_p^\times$ immediately from surjectivity of $\operatorname{inv}_w$.

---

## 6. Human sources

- A. Wiles, *Modular elliptic curves and Fermat's last theorem*, Annals of Mathematics (2) 141 (1995), no. 3, pp. 443-551.
- J. Tate, *Duality theorems in Galois cohomology over number fields*, in *Proceedings of the International Congress of Mathematicians (Stockholm, 1962)*, Institut Mittag-Leffler, Djursholm, 1963, pp. 288-295; and G. Poitou, *Cohomologie galoisienne des modules finis*, Travaux et Recherches Mathematiques, No. 13, Dunod, Paris, 1967.
- J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, Second Edition, Grundlehren der mathematischen Wissenschaften, Vol. 323, Springer-Verlag, Berlin, 2008.

*Notes on attribution and novelty:*
- The local-global Selmer cardinality ratio (`greenbergWiles_card_framedSelmerCocycles`, `GreenbergWiles:42`) and auxiliary-prime Selmer rigidity (`selmerCocyclesTrivialOn_add`, `unram_of_orth`, `AuxiliaryPrime:57-91`) adapt the Greenberg--Wiles formula (Wiles 1995, Proposition 1.6) and Poitou--Tate global reciprocity (Tate 1963; Poitou 1967) to framed local cocycle maps $l : \Lambda \to \prod_i Z^1(D_{v_i}, \rho)$ over totally complex limit number fields $K \le \mathbb{G}_p$.
- Tame cup-product commutator evaluation of local $H^2$ invariants (`inv_deep`, `tate_pair_deep`) corresponds to classical tame local duality (cf. Neukirch, Schmidt, and Wingberg 2008, Chapter VII, Section 7.2); the finite-pushout + framed-Selmer cardinality proof of scalar $2$-cocycle obstruction annihilation (`smul_obstruction`, `Obstruction.Main:41`) is a self-contained $H^1$-counting replacement for local-condition $H^2$ Poitou--Tate duality.

---
