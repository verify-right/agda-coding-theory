# Coding theory in Agda

Constructive proofs about error-correcting codes: Hamming distance, minimum distance and unique decoding, and binary linear codes.

Depends on the Agda standard library 2.4.1 and, for binary linear codes, [agda-finite-fourier](https://github.com/verify-right/agda-finite-fourier) (finite sums), which depends on [agda-polynomial-algebra](https://github.com/verify-right/agda-polynomial-algebra). The decoding-failure bounds also use agda-probability. Register all four in `~/.agda/libraries`. CI pins agda-finite-fourier at `933bd1b` and agda-polynomial-algebra at `51becae` in [agda.yml](.github/workflows/agda.yml).

[Tutorials](TUTORIALS.md) · [Decisions](DECISIONS.md)

## Hamming distance

[HammingDistance.agda](src/Coding/HammingDistance.agda), words `Vec A n` over any alphabet `A` with `_≟_ : DecidableEquality A`.

| Agda | Mathematical content |
|---|---|
| `distance : ∀ {n} → Vec A n → Vec A n → ℕ` | [Hamming distance](https://en.wikipedia.org/wiki/Hamming_distance): the number of differing positions. |
| `weight : A → ∀ {n} → Vec A n → ℕ` | `weight z u` counts the entries different from `z`. |
| `weight-distance : ∀ z {n} (u : Vec A n) → weight z u ≡ distance u (replicate n z)` | Weight is distance from the constant word. |
| `distance-self`, `distance-sym`, `distance-zero` | $d(u,u)=0$, $d(u,v)=d(v,u)$, $d(u,v)=0\Rightarrow u=v$. |
| `triangle : ∀ {n} (u v w : Vec A n) → distance u v ≤ distance w u + distance w v` | Triangle inequality, in the form used for decoding. `triangle′` gives $d(u,w)\le d(u,v)+d(v,w)$. |

Together these make `distance` a metric with values in ℕ.

## Unique decoding

[UniqueDecoding.agda](src/Coding/UniqueDecoding.agda), for any encoder `encode : M → Vec A k`. `DistanceAtLeast d` states that codewords at distance below `d` encode equal messages. It is the positive form of "minimum distance at least `d`" and needs no decidable equality on `M`.

| Agda | Mathematical content |
|---|---|
| `Radius.unique : ∀ w x y → distance w (encode x) ≤ t → distance w (encode y) ≤ t → x ≡ y` | If the minimum distance is at least $2t+1$, a word lies within distance $t$ of at most one codeword. |
| `Radius.certified : (decode : Vec A k → M) → ∀ w x → distance w (encode (decode w)) ≤ t → distance w (encode x) ≤ t → decode w ≡ x` | A decoder output that re-encodes within $t$ of the received word is correct, whatever the algorithm. |
| `Radius.nearest-correct : (decode : Vec A k → M) → (∀ w x → distance w (encode (decode w)) ≤ distance w (encode x)) → ∀ w x → distance w (encode x) ≤ t → decode w ≡ x` | Nearest-codeword decoding corrects every pattern of at most $t$ errors. |
| `decoder-distance : ∀ t decode → (∀ w x → distance w (encode x) ≤ t → decode w ≡ x) → DistanceAtLeast (suc (t + t))` | Conversely, a decoder that corrects every pattern of at most $t$ errors forces minimum distance at least $2t+1$. Two codewords within $2t$ have a common word within $t$ of both (`HammingDistance.between-split`). |

[Repetition.agda](src/Coding/Examples/Repetition.agda) instantiates the module for the binary repetition code of length 3: `separated : DistanceAtLeast 3`, and `corrects-one` shows that majority decoding corrects one error.

See: MacWilliams and Sloane, *The Theory of Error-Correcting Codes*, ch. 1, §3 (a code of minimum distance $d$ corrects $\lfloor (d-1)/2\rfloor$ errors). Mathlib states the triangle inequality as `hammingDist_triangle` in [Mathlib.InformationTheory.Hamming](https://leanprover-community.github.io/mathlib4_docs/Mathlib/InformationTheory/Hamming.html). Rocq: [infotheo](https://github.com/affeldt-aist/infotheo) `ecc_classic`, Affeldt, Garrigue and Saikawa, [A Library for Formalization of Linear Error-Correcting Codes](https://doi.org/10.1007/s10817-019-09538-8), J. Automated Reasoning 64, 2020.

## Information sets and MDS codes

[InformationSet.agda](src/Coding/InformationSet.agda) works over any finite alphabet in the sense of agda-probability `Probability.Finite`, with $q$ symbols. A mask $s$ selects positions; `agree s u v` says that $u$ and $v$ agree on them, and `Local s E` says that $E$ depends only on those symbols. For a code $\mathrm{enc}:M\to A^n$ in which codewords agreeing on $s$ encode equivalent messages and $|M|=q^{|s|}$, the restriction of the codeword of a uniform message to $s$ is uniform: $q^{n-|s|}\sum_mE(\mathrm{enc}\,m)=\sum_{w\in A^n}E(w)$ (`Code.uniform-on`). The proof counts pairs $(m,w)$ that agree on $s$ in two ways. Each codeword agrees with $q^{n-|s|}$ words (`neighbours`), and each word agrees with exactly one codeword (`Code.N-one`, by the counting pigeonhole principle). For an MDS code with $q^K$ messages, every set of $K$ positions is an information set. Then every mask with $|s|\le K$ extends to one with exactly $K$ positions (`extend`), and the symbols on $s$ are independent and uniform (`MDS.independent`):
$$q^{n-K}\sum_m\prod_{j\in s}g_j(\mathrm{enc}(m)_j)=\prod_{j\in s}\sum_xg_j(x)\cdot q^{\,n-|s|}.$$
Over an alphabet with propositional equality, [MDS.agda](src/Coding/MDS.agda) connects this to Hamming distance. Words that agree on $s$ are within distance $n-|s|$ (`agree-distance`). So minimum distance above $n-K$ makes every $K$-set an information set (`information`), and so does a decoder that corrects every pattern of at most $t$ errors when $n=K+2t$ (`from-decoder`). This is the orthogonal-array property of MDS codes (MacWilliams and Sloane, *The Theory of Error-Correcting Codes*, 1977, Ch. 11). [Examples/InformationSet.agda](src/Coding/Examples/InformationSet.agda) checks it for the binary parity code $(a,b)\mapsto(a,b,a+b)$ by evaluation.

## Binary linear codes

[Binary.agda](src/Coding/Binary.agda): words `Word n = Fin n → Bool`, matrices `Matrix m n = Fin m → Word n`, arithmetic in the Boolean ring `xor-∧-commutativeRing` of the standard library, and sums from agda-finite-fourier's `Algebra.FiniteSums`. A linear code is the kernel of a parity-check matrix `H`; `apply H e` is the syndrome of `e`.

| Agda | Mathematical content |
|---|---|
| `syndrome-add : ∀ {m n} (H : Matrix m n) e f → apply H (e ⊞ f) ≐ (apply H e ⊞ apply H f)` | $H(e+f)=He+Hf$. |
| `syndrome-coset : ∀ {m n} (H : Matrix m n) e c → Kernel H c → apply H (e ⊞ c) ≐ apply H e` | Adding a codeword does not change the syndrome. |
| `adjoint : ∀ {m n} (H : Matrix m n) (a : Word m) (b : Word n) → dot a (apply H b) ≡ dot (apply (tr H) a) b` | $\langle a,Hb\rangle=\langle H^{T}a,b\rangle$. |
| `boundary-cycle : ∀ {m k n} (X : Matrix m n) (Z : Matrix k n) → Orthogonal X Z → ∀ s → Kernel X (apply (tr Z) s)` | If the rows of $Z$ are orthogonal to the rows of $X$, the row space of $Z$ lies in $\ker X$, i.e. in the dual of the row space of $X$. |
| `cycle-rows` | The converse of `boundary-cycle`. |
| `dot-comm`, `dot-add`, `dot-unit`, `dot-cat` | Symmetry, linearity and coordinate selection of the dot product, and its value on concatenations. |

[BinaryDistance.agda](src/Coding/BinaryDistance.agda) relates the two representations:

| Agda | Mathematical content |
|---|---|
| `xor-weight : ∀ {n} (u v : Vec Bool n) → weight false (zipWith _xor_ u v) ≡ distance u v` | Over GF(2), $d(u,v)=\mathrm{wt}(u+v)$. |
| `word-weight : ∀ {n} (a b : Word n) → weight false (tabulate (a ⊞ b)) ≡ distance (tabulate a) (tabulate b)` | The same for functional words. |

[CommutingShifts.agda](src/Coding/CommutingShifts.agda), over any commutative ring at level zero: actions $f\mapsto\sum_t a_t\, f\circ s_t$ of families of index maps.

| Agda | Mathematical content |
|---|---|
| `Family.commute : (∀ t u i → s u (s t i) ≡ s t (s u i)) → ∀ a b f i → act a (act b f) i ≈ act b (act a f) i` | Commuting index maps give commuting actions. |
| `GroupAction.commute` | Translations in a finite abelian group commute; so do quasi-cyclic (circulant) products. |
| `GroupAction.convolution-action : ∀ a f i → Push.convolution _∙_ a f i ≈ F.act a f i` | The action is group convolution. |

## Zero-syndrome filter

[ParityFilter.agda](src/Coding/ParityFilter.agda). `filter H x` is the standard library's decision of `Kernel H x` (`Data.Fin.Properties.all?`), read as a Boolean.

| Agda | Mathematical content |
|---|---|
| `filter-complete`, `filter-sound` | `filter H x ≡ true` exactly when $Hx = 0$. |
| `filter-coset : Kernel H c → filter H (x ⊞ c) ≡ filter H x` | Adding a codeword does not change the verdict. |
| `separated-filter` | If a coarse test accepts no nonzero codeword, the coarse test and the filter together accept only $0$. |
| `single-error-detected` | The [7,4] Hamming check matrix rejects every single-bit error. |
| `no-checks-pass`, `nonzero-witness` | With no checks a nonzero word passes. |

## Nearest-neighbour decoding failure

Let $c_0$ be sent, $e$ the error, $y=c_0\oplus e$ the received word, $c_1$ another codeword and $c=c_0\oplus c_1$. Counting coordinates gives `competitor-distance`:
$$d(y,c_1)+2\lvert e\wedge c\rvert=d(y,c_0)+\lvert c\rvert.$$
In [NearestNeighbour.agda](src/Coding/NearestNeighbour.agda), `at-least-as-close` and `as-close-if` show that $c_1$ is at least as close as $c_0$ exactly when $2\lvert e\wedge c\rvert\ge\lvert c\rvert$; `strictly-closer` and `strictly-closer-only-if` show that $c_0$ is strictly closer exactly when $2\lvert e\wedge c\rvert<\lvert c\rvert$. Equality is the tie case.

[NearestNeighbourFailure.agda](src/Coding/NearestNeighbourFailure.agda) takes any finite family `code : Fin K → Vec Bool n` and a decoder with a proof `nearest` that it returns a closest codeword. A minimum-distance decoder is a hypothesis here, not an assumption about the algorithm: the theorem applies to a concrete decoder only through such a proof. For arbitrary weights on outcomes $\omega$, each with a sent index and an error, `failure-bound` proves
$$\Pr[\text{decode}\ne\text{sent}]\le\sum_k\Pr\big[k\ne\text{sent}\wedge 2\lvert e\wedge(c_{\text{sent}}\oplus c_k)\rvert\ge\lvert c_{\text{sent}}\oplus c_k\rvert\big].$$
`Symbols.failure-bound` is the same bound for symbols of any type with decidable equality and a complete enumeration `Fin K → S`, and for received words of any type read as bit vectors; the `Fin K` version is its instance. Ties count as failures. The error distribution is arbitrary: coordinates may be dependent and need not follow a binary symmetric channel. For a linear code and a fixed sent word, the differences $c_{\text{sent}}\oplus c_k$ run over the nonzero codewords. Proposition 6.1.3 of the [HQC specification v5.1](https://pqc-hqc.org/doc/hqc_specifications_v5.1.pdf) is this union bound evaluated under a binary symmetric channel. [Examples/NearestNeighbour.agda](src/Coding/Examples/NearestNeighbour.agda) checks it on the repetition code of length 3, where it is tight (4 failures out of 8 patterns).

The probability statements come from [agda-probability](../agda-probability) and hold for weights in any ordered semiring.

## Block failures under a weight-shell error

[BlockFailure.agda](src/Coding/BlockFailure.agda) handles a received word made of blocks. A block is any finite set of points with a size (`Block`); `bits m` is the set of binary words of length $m$ sized by Hamming weight, and block lengths may differ. Block $i$, received as $a$, is decoded correctly with weight $s_i(a)$ and wrongly with weight $f_i(a)$. Failures are independent across blocks given the whole tuple of blocks; a deterministic decoder has $s_i,f_i\in\{0,1\}$. Write $G_i(w)=\sum_{|a|=w}s_i(a)$ and $B_i(w)=\sum_{|a|=w}f_i(a)$. `block-shells` proves

$$\sum_{|v|=W}\Pr[\text{exactly } j \text{ blocks fail}\mid v]=[z^Wu^j]\prod_i\sum_w\bigl(G_i(w)+uB_i(w)\bigr)z^w,$$

with the coefficient computed one factor at a time (`shellLaw`, applied to the pairs $(G_i,B_i)$ by `shells`); `block-at-most` sums over $j\le t$. Dividing by $\binom{\sum m_i}{W}$ gives the law of the number of failing blocks for a uniform received word of weight $W$. Block failures are independent given the blocks, not given only the total weight. `shellLaw-compose` writes the coefficient as a sum, over size compositions $w_1+\dots+w_k=W$, of the probability of exactly $j$ failures for independent blocks with weights $(G_i(w_i),B_i(w_i))$. Hence `Bounds.shell-improve` follows from `Probability.FailureCount.Bounds.atMost-improve`: replacing $(G_i,B_i)$ by $(G_i-d,B_i+d)$ with $d\ge0$ never increases the at-most-$t$ coefficient. So upper bounds $A_i(w)\ge B_i(w)$ on the failing counts of each shell, paired with their complements $(\binom{m_i}{w}-A_i(w),A_i(w))$, give a lower bound on $\Pr[\text{at most } t \text{ failures}]$, provided $A_i(w)\le\binom{m_i}{w}$. This is the corrected form of Proposition 2 and Theorem 1 of Bitzer et al., [ePrint 2025/2259](https://eprint.iacr.org/2025/2259). [Examples/BlockFailure.agda](src/Coding/Examples/BlockFailure.agda) compares the formula with a direct count on three blocks of $\{00,11\}$ and one trivial block.

## Ties under uniform tie-breaking

[TieBound.agda](src/Coding/TieBound.agda) bounds the expected number of failures of a nearest-codeword decoder that breaks ties uniformly. For each error pattern the outcome is `lost` (another codeword is strictly closer) or `tied k` (the sent codeword and $k$ others are nearest; success probability $1/(k+1)$). Let $C$ be the number of patterns, $F$ the number lost, $T$ the sum of $k$ and $S$ the expected number of successes. `guarded`: if $F\le U\le C$, $T\le K$ and $K\ge0$, then $z^2(z+K)\le(z+K)^2S$ for $z=C-U$; `guarded-positive` cancels $z+K>0$, so the expected number of failures is at most $C-z^2/(z+K)$. `halves` gives the simpler bound $C-S\le F+T/2$, since a pattern tied with $k$ others fails with probability $k/(k+1)\le k/2$ (`half-share`). The proof applies the tangent-line inequality $2az-mz^2\le a^2/m$ (`tangent`, from $(a-mz)^2\ge0$) to each tied pattern with $a=z+K$; this is the finite Cauchy–Schwarz inequality $(\sum m\,a_m)(\sum a_m/m)\ge(\sum a_m)^2$ with its optimal multiplier fixed in advance. Equality needs $F=U$, $T=K$ and $m=(z+K)/z$ for every tied pattern.

[TieOutcomes.agda](src/Coding/TieOutcomes.agda) derives the hypotheses from distance comparisons. Each error pattern compares the sent codeword with every competitor (`closer`, `equal`, `farther`); its `outcome` is `lost` if some competitor is closer and `tied t` otherwise. Then $F\le\sum_c\#\{e: c\text{ closer}\}$ (`losses-bound`), $T\le\sum_c\#\{e: c\text{ equal}\}$ (`ties-bound`), and, by the second Bonferroni inequality, $\sum_c\#\{e: c\text{ closer}\}\le F+\sum_{c<c'}\#\{e: c,c'\text{ closer}\}$ (`losses-lower`). `Certified.lower` turns the last inequality into the lower bound $\sum_c\#\{e: c\text{ closer}\}-\sum_{c<c'}\#\{e: c,c'\text{ closer}\}\le C-S$ for any tie rule, since lost patterns always fail (`lost-fail`). `Certified.guarded` and `Certified.halves` restate `guarded` and `halves` with these counts.

[ChungErdos.agda](src/Coding/ChungErdos.agda) proves the second-moment lower bound $S^2\le F\,(S+2P)$ with $S=\sum_c\#\{e: c\text{ closer}\}$ and $P=\sum_{c<c'}\#\{e: c,c'\text{ closer}\}$ (`chung-erdos`): the Chung–Erdős inequality $\Pr[\bigcup A_c]\ge(\sum\Pr A_c)^2/\sum_{c,c'}\Pr[A_c\cap A_{c'}]$ (K. L. Chung, P. Erdős, *On the application of the Borel–Cantelli lemma*, Trans. AMS 72 (1952) 179–186, [doi:10.1090/S0002-9947-1952-0045327-5](https://doi.org/10.1090/S0002-9947-1952-0045327-5)). The proof is Cauchy–Schwarz without division (`Support.cauchy-schwarz`): $2FSk_e\le F^2k_e^2+S^2[e\text{ lost}]$ per pattern, summed, then $F$ cancelled. It beats Bonferroni when $2P>S$ and stays positive when Bonferroni is negative. Summing $(k_e-r)(k_e-r-1)\ge0$ over lost patterns gives the Dawson–Sankoff bound $2rS\le r(r+1)F+2P$ for every integer $r$ (`dawson-sankoff`; D. A. Dawson, D. Sankoff, *An inequality for probabilities*, Proc. AMS 18 (1967) 504–507).

[Examples/RepeatedReedMuller.agda](src/Coding/Examples/RepeatedReedMuller.agda) evaluates these counts for the $[128s,8,64s]$ code (RM(1,7) with each coordinate repeated $s$ times), with the codeword pairs counted as in the paper's Appendix D.1. At $s=3$, $w=169$ the bound of Eq. (10) as printed is below the Bonferroni lower bound (`below-bonferroni`); at $s=1$, $w=53$ it is negative (`negative`). At $s=3$, $w=169$ and $s=1$, $w=52$ it is below the Chung–Erdős bound (0.0947 against 0.6608, 0.1089 against 0.7985; `below-chung-erdos`, `below-chung-erdos-52`), and below the Dawson–Sankoff bound (0.6873 with $r=2$, 0.7990 with $r=3$; `below-dawson-sankoff`, `below-dawson-sankoff-52`).

This is the Cauchy–Schwarz step of [ePrint 2026/461](https://eprint.iacr.org/2026/461), Appendix D.1, with the hypothesis $U\le C$ stated. There $U=254N_{w,1}$, $K=254M_{w,1}$ and $C=\binom{128s}{w}$. Equation (10) prints the condition $N_{w,1}<\binom{128s}w$ in place of $254N_{w,1}<\binom{128s}w$. Without $U\le C$ the conclusion fails: [Examples/TieBound.agda](src/Coding/Examples/TieBound.agda) gives $C=3$, $F=2$, $U=4$, $K=3/2$ with $z^2(z+K)=1/2>1/4=(z+K)^2S$, and checks an equality case.

## Krawtchouk polynomials

[Krawtchouk.agda](src/Coding/Krawtchouk.agda) computes the Fourier transform of the set of weight-$k$ words in $\mathbb F_2^n$. For $y$ with $a$ ones and $b$ zeros, `character-krawtchouk` proves
$$\sum_{|z|=k}(-1)^{y\cdot z}=K_k(a;n),$$
the coefficient of $t^k$ in $(1-t)^a(1+t)^b$ (MacWilliams and Sloane, *The Theory of Error-Correcting Codes*, ch. 5, §7). The generating function $\sum_z(-1)^{y\cdot z}t^{|z|}$ gains a factor $1+(-1)^{y_i}t$ per coordinate (`character-cons`), and these factors commute (`times-comm`). `krawtchouk-binomial` gives $K_k(0;n)=\binom nk$. So the uniform distribution on weight-$k$ words has transform $K_k(|y|;n)/\binom nk$, which depends on $y$ only through $|y|$. `character-count` restates the sum over agda-probability's enumeration `vectors`: $K_k(|y|;n)$ is the number of weight-$k$ words $z$ with $|y\wedge z|$ even minus the number with $|y\wedge z|$ odd (`dot-odd`: $y\cdot z$ is the parity of $|y\wedge z|$). Since the two counts add up to $\binom nk$ (agda-probability's `fixed-weight-count`), the odd count is $(\binom nk-K_k(|y|;n))/2$; this last step is not stated in Agda. The examples check $K_2(\cdot\,;4)=(6,0,-2,0,6)$, and compare one value with the defining sum over all 16 words.

## Coset weight enumerators

[CosetEnumerator.agda](src/Coding/CosetEnumerator.agda) counts the words of weight $w$ that a binary $k\times n$ matrix $A$ maps to $y$, $N(A,y,w)=\#\{x:|x|=w,\ Ax=y\}$ (`fibre`). `coset-krawtchouk` proves
$$2^kN(A,y,w)=\sum_{u\in\mathbb F_2^k}(-1)^{u\cdot y}K_w(|A^{\mathsf T}u|;n).$$
Taken coefficientwise in $w$, this is the division-free identity $2^k\sum_wN(A,y,w)z^w=\sum_u(-1)^{u\cdot y}(1+z)^{n-|A^{\mathsf T}u|}(1-z)^{|A^{\mathsf T}u|}$. For a parity-check matrix and $y=0$ it is the MacWilliams identity in Krawtchouk form (MacWilliams and Sloane, ch. 5, Theorem 1). The proof combines `character-krawtchouk`, the adjoint law $u\cdot Ax=A^{\mathsf T}u\cdot x$ (`Binary.adjoint`) and `orthogonality`: $\sum_u(-1)^{u\cdot v}$ is $2^k$ if $v=0$ and $0$ otherwise. Consequences: the Krawtchouk sum is nonnegative (`nonnegative`), and $\sum_yN(A,y,w)=\binom nw$ (`normalization`). So for $x$ uniform of weight $w$, $\Pr[Ax=y]=N(A,y,w)/\binom nw$. [Examples/CosetEnumerator.agda](src/Coding/Examples/CosetEnumerator.agda) evaluates both sides for the $[7,4]$ Hamming parity checks and for two rows of a circulant matrix. For two circulant rows the right side depends only on the row weights and on the weight of their sum.

[SourceCharacters.agda](src/Coding/SourceCharacters.agda) treats $Y=c\oplus A_1X_1\oplus\dots\oplus A_rX_r\in\mathbb F_2^m$ for independent $X_a$ uniform of weight $k_a$ in $\mathbb F_2^{n_a}$ (`Sources`). For every mask $M$, `product-law` proves $\sum_{x_1,\dots,x_r}(-1)^{M\cdot Y}=(-1)^{M\cdot c}\prod_aK_{k_a}(|A_a^{\mathsf T}M|;n_a)$, and `walsh` inverts it for the joint fibre $N(S,c,y)=\#\{(x_a):Y=y\}$:
$$2^mN(S,c,y)=\sum_{u\in\mathbb F_2^m}(-1)^{u\cdot(c\oplus y)}\prod_aK_{k_a}(|A_a^{\mathsf T}u|;n_a).$$
Selecting output coordinates composes with the $A_a$. Only the sources are independent; output bits are not assumed independent. With $r=1$, $c=0$ this is `coset-krawtchouk`; `LinearCharacter.linear₂`, `linear₃` are the cases $r=2,3$ of `product-law`. Raw moments of the weight reduce to characters: with $s(y)=m-2|y|=\sum_i(-1)^{y_i}$, `moment` proves $\sum(-1)^{M\cdot Y}s(Y)^r=\Phi_r(M)$ where $\Phi_0$ is the character sum and $\Phi_{r+1}(M)=\sum_i\Phi_r(M\oplus\delta_i)$; so $\sum(m-2|Y|)^r$ is a sum of $m^r$ Krawtchouk products.

[Parseval.agda](src/Coding/Parseval.agda) proves Parseval's identity for the Walsh–Hadamard transform $\hat f(u)=\sum_x(-1)^{u\cdot x}f(x)$ over $\mathbb Z$: $\sum_u\hat f(u)\hat g(u)=2^n\sum_xf(x)g(x)$ (`parseval`; O'Donnell, *Analysis of Boolean Functions*, §1.4, in normalized form). The proof reuses `orthogonality` and sums against $[x\oplus y=0]$ (`delta`). With Cauchy–Schwarz, $(\sum_x b(x))^2\le2^n\sum_xb(x)^2$ (`cauchy-schwarz`), it bounds the L1 distance of two measures by their transforms: $(\sum_x|P(x)-Q(x)|)^2\le\sum_u(\hat P(u)-\hat Q(u))^2$ (`l1-walsh`, `hat-sub`). For probability distributions the left side is $4\,\mathrm{TV}(P,Q)^2$ and $\hat P(u)=\mathbb E_P(-1)^{u\cdot x}$. With $f$ the indicator of an event $A$, Parseval expands its probability: $\sum_u\hat 1_A(u)\hat P(u)=2^nP(A)$ (`event-walsh`). [Examples/Parseval.agda](src/Coding/Examples/Parseval.agda) evaluates both sides for two measures on $\mathbb F_2^2$.

## Fixed-count erasure selection

[ErasureSelection.agda](src/Coding/ErasureSelection.agda): $n$ positions with distinct keys and error flags. The $\epsilon$ positions with the smallest keys are erased (`kept`), and $K$ counts the kept errors. Let $A(\theta)$ and $C(\theta)$ count the errors and the correct positions with key at least $\theta$.

| Agda | Mathematical content |
|---|---|
| `Keys.kept-count` | Exactly $n-\epsilon$ positions are kept. The ranks of distinct keys form a bijection onto $\{0,\dots,n-1\}$, by the counting pigeonhole principle of agda-probability `Probability.Finite`. |
| `Keys.witness` | If $r\le A(\theta)$ and $C(\theta)+r\le n-\epsilon$ for some $\theta$, then $r\le K$. |
| `Keys.exact` | At the smallest kept key, $K=A(\theta)$ and $K+C(\theta)=n-\epsilon$. |
| `compare` | If every threshold sees at least as many errors and at most as many correct positions, then $K$ does not decrease. |

[PartitionErasures.agda](src/Coding/PartitionErasures.agda) applies this to the partition-based errors-and-erasures decoder of [ePrint 2026/656](https://eprint.iacr.org/2026/656), Section 4.3. A position's state is (wrong?, reliability α). The key is $\alpha n+i$, so ties are broken by position. The outer decoder fails when more than $t$ kept positions are wrong (`fails`). States are ordered from best to worst (`_⊑_`, the paper's order (6)).

| Agda | Mathematical content |
|---|---|
| `kept-errors-mono` | Worse states in the product order keep at least as many wrong positions (the paper's Lemma 4). |
| `thresholds` | On this total order, dominance of the state laws follows from the threshold inequalities (the form checked in the paper's Lemma 5). |
| `dfr-dominated` | For independent positions, replacing each state law by a dominating one cannot decrease the failure probability (the paper's Proposition 6). The proof is the hybrid argument of agda-probability `Probability.Dominance`. The state laws are natural-number weights, so they are nonnegative. In the paper this needs a condition on the inner failure bound $\bar P_{\mathrm{in}}$ of its Theorem 2. |

[Examples/PartitionErasures.agda](src/Coding/Examples/PartitionErasures.agda) computes the kept errors for three positions with one erasure by `refl`.
## Shamir secret sharing

[Shamir.agda](src/Coding/Shamir.agda) implements Shamir's scheme ([CACM 22(11), 1979](https://doi.org/10.1145/359168.359176)) over a commutative ring. The secret $s$ is the constant coefficient of $s+a_1X+\dots+a_kX^k$, and the shares are its values at nonzero, pairwise distinct nodes. The proofs reuse agda-polynomial-algebra's Newton interpolation. Inverses of node differences are supplied as data, so no field is needed.

| Agda | Statement |
|---|---|
| `reconstruct-correct` | $k+1$ shares determine $s$; this is `Newton.recover` at the constant coefficient. |
| `share-+`, `reconstruct-+` | Sharing and reconstruction are linear. |
| `simulate-shares`, `simulate-unique` | For each secret $s$, the map $(a_1,\dots,a_k)\mapsto$ (shares at $k$ nodes) is a bijection with explicit inverse `simulate s`, built by interpolating through $(0,s)$ and the shares. |

The bijection gives perfect privacy. [ShamirPrivacy.agda](src/Coding/ShamirPrivacy.agda) proves it as a statement about sums over a finite ring (agda-probability `Probability.Finite`). Every share vector has exactly one coefficient vector (`fibre-one`), so $\sum_a h(\mathrm{shares}(s,a))=\sum_y h(y)$ for every $h$ that respects the ring's equivalence (`uniform-shares`). With uniform coefficients, every $k$-tuple of shares has probability $|R|^{-k}$, whatever the secret (`secret-independent`). [Examples/ShamirPrivacy.agda](src/Coding/Examples/ShamirPrivacy.agda) makes $\mathbb Z/7$ a finite setoid and checks the fibre count for two nodes by evaluation. [Examples/Shamir.agda](src/Coding/Examples/Shamir.agda) works over $\mathbb Z/7$ with threshold 2. It shares $5$ with the polynomial $5+2X$ and reconstructs it from two shares. It also counts that, for each pair $(s,y)$, exactly one coefficient gives share $y$ at node 3. Shares are codewords of a Reed–Solomon code ([McEliece and Sarwate, CACM 24(9), 1981](https://doi.org/10.1145/358746.358762)). Robust reconstruction with an RS decoder is not formalized here.

## Provenance

| Module | Source | Change |
|---|---|---|
| `Coding.HammingDistance` | Quest 28 `HQC/SymbolDistance.agda` (`miss`, `distance`, `triangle`) and `HQC/Moments.agda` (`weight`) | Byte alphabet replaced by any alphabet with decidable equality; symmetry, `distance-zero` and `weight-distance` added. |
| `Coding.UniqueDecoding` | Quest 28 `HQC/SymbolDistance.agda` (`unique`, `certified`) | Separated from the Reed–Solomon code: the minimum-distance bound is a hypothesis. |
| `Coding.Binary` | agda-qec `main` (`fedf629`) `src/Coding/Binary.agda`, from Quest 26 | Unchanged. |
| `Coding.CommutingShifts` | agda-qec `vector-decoders` (`a2bce13`) `src/Coding/CommutingShifts.agda`, from Quest 26 | Unchanged. |
| `Coding.BinaryDistance` | New | Relates `Coding.Binary` words to `Coding.HammingDistance`. |
| `Coding.ParityFilter` | Quest 22 `Bridges/ParityFilter.agda` | `allZero` and its two lemmas replaced by the standard library's decision procedure; the Hamming matrix is defined here (it equals agda-qec's `Coding.Hamming.H`). |

[AgreementList.agda](src/Coding/AgreementList.agda) proves a finite
pairwise-agreement list bound over any alphabet with decidable equality, using
constructive incidence selection and Cauchy–Schwarz. The
[agreement tutorial](docs/agreement-list-bound.md) states the hypotheses and
explains the [PolynomialList.agda](src/Coding/PolynomialList.agda)
evaluation-code specialization and its assumptions.
