# Coding theory in Agda

Constructive proofs about error-correcting codes: Hamming distance, minimum distance and unique decoding, and binary linear codes.

Depends on the Agda standard library 2.4.1.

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

## Provenance

| Module | Source | Change |
|---|---|---|
| `Coding.HammingDistance` | Quest 28 `HQC/SymbolDistance.agda` (`miss`, `distance`, `triangle`) and `HQC/Moments.agda` (`weight`) | Byte alphabet replaced by any alphabet with decidable equality; symmetry, `distance-zero` and `weight-distance` added. |
| `Coding.UniqueDecoding` | Quest 28 `HQC/SymbolDistance.agda` (`unique`, `certified`) | Separated from the Reed–Solomon code: the minimum-distance bound is a hypothesis. |
