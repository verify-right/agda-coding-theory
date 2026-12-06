# Bounding a list by pairwise agreements

Suppose three candidate words of length three each agree with a received word
in two positions, while any two candidates agree with each other in at most
one position. Their agreement sets can be `{0,1}`, `{1,2}`, and `{0,2}`.
Can a fourth candidate satisfy the same conditions?

For `L` candidates, length `n`, at least `a` agreements with the received word,
and at most `q` mutual agreements, choose exactly `a` agreement positions for
each candidate. If two selected sets meet at a position, both candidates equal
the received symbol there, so they agree with each other there. Counting
incidences and applying Cauchy–Schwarz gives

```text
L(a² − nq) ≤ n(a − q),
```

provided `q ≤ a` and `nq ≤ a²`. For the example, the bound is `L ≤ 3`.
[AgreementList.agda](../src/Coding/AgreementList.agda) proves this for any
alphabet with decidable equality. It uses constructive finite subset selection
and the incidence theorem in agda-probability. A family must be nonempty and
indexed without repeating a candidate in a way that violates the supplied
pairwise-agreement hypothesis.

[PolynomialList.agda](../src/Coding/PolynomialList.agda) specializes the
bound to degree-at-most-`d` polynomials: the root bound supplies `q = d`.
It assumes distinct evaluation points, coefficientwise distinct polynomials,
a commutative ring without zero divisors, and decidable value equality.
`DistinctCoefficients.bound` derives nonzero differences from coefficientwise
distinctness using the ring equality. This
is a list-size bound; it does not construct a list decoder. See Haböck,
[*A summary on the FRI low degree test*, Appendix A](https://eprint.iacr.org/2022/1216).

**Exercise.** Apply the bound with `n = 7`, `a = 3`, and `q = 1`. Why is the
result uninformative if `a² = nq`?
