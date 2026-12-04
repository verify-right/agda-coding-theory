{-# OPTIONS --safe --without-K #-}
-- Examples for Coding.TieBound.
module Coding.Examples.TieBound where

open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; _/_; _*_; _-_; _+_)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.TieBound

-- Equality case: four patterns, each tied with one other codeword
-- (m = 2), U = 0, K = 4. Then z = 4, z + K = 8 = 2z, and
-- z²·(z + K) = 128 = (z + K)²·S, with S = 2.
pairs = tied 1 ∷ tied 1 ∷ tied 1 ∷ tied 1 ∷ []

pairs-successes : successes pairs ≡ + 2 / 1
pairs-successes = refl

pairs-equality : (size pairs - + 0 / 1) * (size pairs - + 0 / 1) * ((size pairs - + 0 / 1) + + 4 / 1)
               ≡ ((size pairs - + 0 / 1) + + 4 / 1) * ((size pairs - + 0 / 1) + + 4 / 1) * successes pairs
pairs-equality = refl

-- Without U ≤ C the conclusion fails: C = 3, F = 2, S = 1, T = 0, with
-- U = 4 > C and K = 3/2. Then z = −1, z + K = 1/2, and
-- z²·(z + K) = 1/2 > 1/4 = (z + K)²·S. Read as a failure bound,
-- C − z²/(z + K) = 1 is below the actual F = 2 failures.
unguarded = lost ∷ lost ∷ tied 0 ∷ []

unguarded-left : (size unguarded - + 4 / 1) * (size unguarded - + 4 / 1) * ((size unguarded - + 4 / 1) + + 3 / 2) ≡ + 1 / 2
unguarded-left = refl

unguarded-right : ((size unguarded - + 4 / 1) + + 3 / 2) * ((size unguarded - + 4 / 1) + + 3 / 2) * successes unguarded ≡ + 1 / 4
unguarded-right = refl
