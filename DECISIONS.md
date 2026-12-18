# Decision log

**Words as vectors over a decidable alphabet.** `Coding.HammingDistance` uses `Vec A n` and a `DecidableEquality A`, which covers bytes, field elements and Booleans. Binary linear algebra (`Coding.Binary`) uses `Fin n → Bool`, the representation of agda-qec and of the finite sums in agda-finite-fourier; `Coding.BinaryDistance` relates the two by `tabulate`.

**Minimum distance stated positively.** `DistanceAtLeast d` is `∀ x y → distance (encode x) (encode y) < d → x ≡ y`, so no decidable equality on messages is required. This is the form produced by the HQC Reed–Solomon proof (`close-codewords`).

**Weight relative to a chosen symbol.** `weight z` counts entries different from `z`, so the module needs no algebraic structure on the alphabet. For a group with zero `z`, the identity weight (u − v) = distance u v depends on the operation and is proved per instance.

**Open: linear codes over general fields.** Reed–Solomon encoding and decoding are proved in agda-hqc for the field GF(2⁸) with its byte representation. Generalizing them to any field with decidable equality would move them here; see agda-hqc DECISIONS.md.

**Overlap with agda-qec.** `Coding.Binary` and `Coding.CommutingShifts` are copies of the agda-qec modules of the same names, which agda-qec's branches were not changed to remove. Once this library is published, agda-qec can depend on it and delete its copies; module names were kept identical for that purpose. agda-qec's `Coding.Distance` (CSS logical distance) and `Coding.Hamming` (the [7,4] Hamming code) are different results and do not clash with `Coding.HammingDistance`.
