# Correction with known context

Suppose a decoder knows which family of errors may have occurred. Two
different codewords can cause ambiguity only if their errors come from the
same family. For example, take all one-bit words as codewords. If the known
context says the error is always `0`, decode by leaving the received bit
alone. If it says the error is always `1`, decode by flipping the bit.
Without the context, received `0` can mean either codeword `0` with error
`0` or codeword `1` with error `1`.

For a context `k`, let `Eₖ` be its error set and let `ΔEₖ` contain the XOR
of every pair of its errors. If a binary code `C` is closed under XOR, then
the following are equivalent when `C` contains zero:

* Every received word has at most one codeword explanation within each
  known context.
* Every codeword in every `ΔEₖ` is zero.

Indeed, equality `c ⊕ a = d ⊕ b` gives `c ⊕ d = a ⊕ b`. Closure puts
the left side in the code and the right side is a same-context difference.
Conversely, an offending nonzero codeword gives two explanations using
that word and zero. The [formal proof](../src/Coding/ContextualCorrection.agda)
states the two directions separately: `sufficient` needs XOR closure;
`necessary` needs zero membership. Neither direction assumes that the
context or error family is finite or decidable. The
[one-bit example](../src/Coding/Examples/ContextualCorrection.agda) checks
the context advantage above.

This is the uniqueness criterion underlying Lemma 5 of
[*HQC Beyond the BSC*](https://eprint.iacr.org/2025/648). The theorem
establishes uniqueness; it does not construct an efficient decoder or
establish a probability of decoding failure. The generalized Gilbert
construction specializes it to a single context.

`Coding.ImageGilbert` adapts the Gilbert scan to a decidable Boolean set of
finite vectors. It converts the predicate to functional words and proves that
the scan's forbidden-set count agrees with the vector count. The caller must
provide membership of the zero vector. This lets applications use their
existing finite image counts directly.

As an exercise, replace the two singleton error families by the same set
`{0,1}`. Which codeword violates the criterion?
