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

For evaluation codes, a separate root bound can establish `q`: two distinct
degree-`< k` polynomials agree at at most `k − 1` distinct evaluation points.
The generic theorem accepts that bound as a hypothesis; it does not yet prove
the polynomial specialization or provide a list decoder. See Haböck,
[*A summary on the FRI low degree test*, Appendix A](https://eprint.iacr.org/2022/1216).

**Exercise.** Apply the bound with `n = 7`, `a = 3`, and `q = 1`. Why is the
result uninformative if `a² = nq`?
