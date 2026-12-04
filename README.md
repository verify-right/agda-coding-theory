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

[Repetition.agda](src/Coding/Examples/Repetition.agda) instantiates the module for the binary repetition code of length 3: `separated : DistanceAtLeast 3`, and `corrects-one` shows that majority decoding corrects one error.

See: MacWilliams and Sloane, *The Theory of Error-Correcting Codes*, ch. 1, §3 (a code of minimum distance $d$ corrects $\lfloor (d-1)/2\rfloor$ errors). Mathlib states the triangle inequality as `hammingDist_triangle` in [Mathlib.InformationTheory.Hamming](https://leanprover-community.github.io/mathlib4_docs/Mathlib/InformationTheory/Hamming.html). Rocq: [infotheo](https://github.com/affeldt-aist/infotheo) `ecc_classic`, Affeldt, Garrigue and Saikawa, [A Library for Formalization of Linear Error-Correcting Codes](https://doi.org/10.1007/s10817-019-09538-8), J. Automated Reasoning 64, 2020.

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
