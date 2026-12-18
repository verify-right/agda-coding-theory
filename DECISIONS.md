# Decision log

**Words as vectors over a decidable alphabet.** `Coding.HammingDistance` uses `Vec A n` and a `DecidableEquality A`, which covers bytes, field elements and Booleans.

**Minimum distance stated positively.** `DistanceAtLeast d` is `∀ x y → distance (encode x) (encode y) < d → x ≡ y`, so no decidable equality on messages is required. This is the form produced by the HQC Reed–Solomon proof (`close-codewords`).

**Weight relative to a chosen symbol.** `weight z` counts entries different from `z`, so the module needs no algebraic structure on the alphabet. For a group with zero `z`, the identity weight (u − v) = distance u v depends on the operation and is proved per instance.

**Open: linear codes over general fields.** Reed–Solomon encoding and decoding are proved in agda-hqc for the field GF(2⁸) with its byte representation. Generalizing them to any field with decidable equality would move them here; see agda-hqc DECISIONS.md.
