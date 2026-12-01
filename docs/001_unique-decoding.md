# Distance and unique decoding

A code sends a message $x$ as a codeword $\mathrm{encode}(x)$, a word of length $k$. The channel changes some symbols. The decoder sees the received word $w$ and must recover $x$.

## Hamming distance

The distance $d(u,v)$ is the number of positions where $u$ and $v$ differ. If the channel changed $e$ symbols, then $d(w,\mathrm{encode}(x))=e$. Distance is symmetric and satisfies the triangle inequality

$$
d(u,v)\le d(w,u)+d(w,v).
$$

`Coding.HammingDistance` proves these facts for words over any alphabet with decidable equality. The proof of the triangle inequality is position by position: if $u_i\ne v_i$, then $w_i$ differs from at least one of them.

## Minimum distance

A code has minimum distance at least $d$ if distinct messages have codewords at distance at least $d$. The library states the contrapositive (`DistanceAtLeast d`): codewords at distance below $d$ come from equal messages. The two forms are equivalent when equality of messages is decidable; the contrapositive is what proofs use and what a decoder correctness proof needs.

## Decoding radius

Let $d \ge 2t+1$. Suppose $w$ is within $t$ of both $\mathrm{encode}(x)$ and $\mathrm{encode}(y)$. Then

$$
d(\mathrm{encode}(x),\mathrm{encode}(y))\le d(w,\mathrm{encode}(x))+d(w,\mathrm{encode}(y))\le 2t<d,
$$

so $x=y$ (`unique`). Two consequences follow without looking at any algorithm:

* `certified`: if a decoder's answer re-encodes to a word within $t$ of $w$, and the true message is also within $t$, the answer is the true message. Anyone can check the first condition by re-encoding.
* `nearest-correct`: a decoder that always returns a nearest codeword corrects every error pattern of weight at most $t$, because its answer is no farther than the true codeword.

## Example

The repetition code $b\mapsto bbb$ has minimum distance 3, so $t=1$. `Coding.Examples.Repetition` proves `separated : DistanceAtLeast 3` by cases, checks that the majority vote is a nearest-codeword decoder on all eight received words, and concludes `corrects-one`.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland, 1977, ch. 1.
* [Hamming distance](https://en.wikipedia.org/wiki/Hamming_distance), [Error detection and correction](https://en.wikipedia.org/wiki/Error_detection_and_correction).
