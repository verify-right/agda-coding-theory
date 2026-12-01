{-# OPTIONS --safe --without-K #-}
-- The zero-syndrome test: a word passes when every parity check is zero.
--
-- filter H x is the standard library's decision procedure for Kernel H x,
-- read as a Boolean, so it is sound and complete by construction. Adding a
-- codeword does not change the verdict, and combining it with any coarser
-- test that separates zero from other codewords detects the zero word.
module Coding.ParityFilter where

open import Coding.Binary
open import Function.Bundles using (Equivalence)
import Data.Bool.Properties as Bool
open import Data.Fin.Base as F using (Fin)
import Data.Fin.Properties as FinP
open import Data.Nat.Base using (ℕ)
open import Relation.Nullary.Decidable using (Dec; yes; no; isYes; fromWitness; toWitness; from-yes)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; trans; sym)

kernel? : ∀ {m n} (H : Matrix m n) (x : Word n) → Dec (Kernel H x)
kernel? H x = FinP.all? (λ i → apply H x i Bool.≟ false)

filter : ∀ {m n} → Matrix m n → Word n → Bool
filter H x = isYes (kernel? H x)

filter-complete : ∀ {m n} (H : Matrix m n) (x : Word n) → Kernel H x → filter H x ≡ true
filter-complete H x k = Equivalence.to Bool.T-≡ (fromWitness k)

filter-sound : ∀ {m n} (H : Matrix m n) (x : Word n) → filter H x ≡ true → Kernel H x
filter-sound H x p = toWitness (Equivalence.from Bool.T-≡ p)

private
  -- Words with the same kernel membership get the same verdict.
  filter-respects : ∀ {m n} (H : Matrix m n) (x y : Word n) →
    (Kernel H x → Kernel H y) → (Kernel H y → Kernel H x) → filter H x ≡ filter H y
  filter-respects H x y to from with kernel? H x | kernel? H y
  ... | yes _ | yes _ = refl
  ... | no _ | no _ = refl
  ... | yes kx | no ¬ky with () ← ¬ky (to kx)
  ... | no ¬kx | yes ky with () ← ¬kx (from ky)

-- Adding a codeword preserves every syndrome and hence the verdict.
filter-coset : ∀ {m n} (H : Matrix m n) (x c : Word n) → Kernel H c → filter H (x ⊞ c) ≡ filter H x
filter-coset H x c ker = filter-respects H (x ⊞ c) x
  (λ k i → trans (sym (syndrome-coset H x c ker i)) (k i))
  (λ k i → trans (syndrome-coset H x c ker i) (k i))

-- If the coarse test passes only nonzero words outside the code, the two
-- tests together accept only the zero word.
separated-filter : ∀ {m n} (H : Matrix m n) (coarse : Word n → Bool) →
  (∀ x → coarse x ≡ true → Kernel H x → x ≐ zero) →
  ∀ x → coarse x ∧ filter H x ≡ true → x ≐ zero
separated-filter H coarse sep x p with coarse x in eq
... | true = sep x eq (filter-sound H x p)

------------------------------------------------------------------------
-- Examples

-- The [7,4] Hamming code: column j is the binary expansion of j + 1, so the
-- columns are distinct and nonzero and every single error is detected.
hamming : Matrix 3 7
hamming i j = bit (ℕ.suc (F.toℕ j)) (F.toℕ i)
  where import Data.Nat.Base as ℕ

single-error-detected : ∀ j → filter hamming (delta j) ≡ false
single-error-detected = from-yes (FinP.all? (λ j → filter hamming (delta j) Bool.≟ false))

-- With no checks a nonzero word passes: some checks are needed.
no-checks : Matrix 0 1
no-checks ()

nonzero-word : Word 1
nonzero-word F.zero = true

no-checks-pass : filter no-checks nonzero-word ≡ true
no-checks-pass = refl

nonzero-witness : nonzero-word F.zero ≡ true
nonzero-witness = refl
