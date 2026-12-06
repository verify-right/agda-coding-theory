# Character sums over binary codes

For a binary word `a`, the parity character of `x` is `(-1)^(a·x)`,
where the dot product is taken modulo two. What happens when we add this
character over every word in a code?

Take the one-bit code `{0, 1}`. For `a = 0`, both terms are `1`, so the
sum is `2`. For `a = 1`, the terms are `1` and `-1`, so the sum is `0`.
The checked [example](../src/Coding/Examples/SubspaceCharacters.agda)
computes both cases.

The same cancellation works for any finite binary code closed under XOR.
Suppose a codeword `t` has `a·t = 1`. Translating every codeword `x` to
`x ⊕ t` permutes the code and changes the sign of its character. Thus the
sum equals its own negative, and is zero. If instead every codeword has
`a·x = 0`, every term is `1`, so the sum is the number of codewords.

[Coding.SubspaceCharacters](../src/Coding/SubspaceCharacters.agda) proves
these statements as `nonorthogonal-code` and `orthogonal`. The code is a
Boolean predicate on finite words; the first theorem assumes that the
predicate respects pointwise equality and is closed under XOR. The more
general `nonorthogonal` only requires invariance under translation by `t`.
The result is an integer identity and uses no division or choice. It is a
building block for weight-enumerator identities, not a proof of the full
MacWilliams identity.

[Coding.CharacterShell](../src/Coding/CharacterShell.agda) sums these
characters over all words of a fixed weight. Interchanging the two finite
sums gives a sum over codewords of Krawtchouk coefficients. The theorem
`shell-transform` holds for any Boolean predicate, even one that is not a
code. Combining it with orthogonality relates the weight distribution of a
linear code to that of its dual.

[Coding.MacWilliamsBinary](../src/Coding/MacWilliamsBinary.agda) makes that
connection constructive. It decides whether a word belongs to the dual by
searching for a codeword with odd pairing. For an XOR-closed predicate `C`
that respects pointwise word equality, `Code.identity` proves

$$|C|\,A_w(C^\perp)=\sum_{x\in C}K_w(\operatorname{wt}(x);n).$$

Here `A_w` counts words of weight `w` and `K_w` is the integer Krawtchouk
coefficient. The equation uses no division, so it also applies to the empty
predicate, although a linear code conventionally contains zero. The
[one-bit example](../src/Coding/Examples/MacWilliamsBinary.agda) checks
dual membership and instantiates the identity. This is a constructive
counterpart of the standard binary MacWilliams coefficient identity.

`Code.event-identity` replaces the weight shell by any Boolean event. It
counts dual words satisfying the event and expresses the result using its
character sums. The coefficient identity specializes this result to a
weight shell; other events can describe several simultaneous constraints.

For two blocks of lengths `m` and `k`, a split weight records the number of
ones in each block. [Coding.SplitCharacters](../src/Coding/SplitCharacters.agda)
proves that the character sum over a split shell factors into the two
Krawtchouk coefficients. It uses `Coding.BlockSums.factor` to factor the sum
over the two blocks. `SplitCode.identity` then applies the arbitrary-event
identity to obtain the split MacWilliams coefficient identity. Its
assumptions on the code are the same as for `Code.identity`; the
[two-bit example](../src/Coding/Examples/SplitMacWilliams.agda) instantiates
two split coefficients for the full code.

For a related treatment of character orthogonality in coding theory, see
Forney, [*Codes on Graphs: Normal Realizations*](https://arxiv.org/abs/0911.5508),
§3. The proofs here are constructive counterparts of the standard argument.

As an exercise, consider the two-bit repetition code `{00, 11}`. Predict
the character sum for `a = 01` and `a = 11`, and identify a translating
codeword in the first case.
