{-# OPTIONS --safe --without-K #-}
module Coding.Examples.SubspaceCharacters where

open import Data.Bool.Base using (true; false)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Binary using (Word; zero)
open import Coding.SubspaceCharacters using (signed; orthogonal; nonorthogonal-code)

-- The one-bit full code contains 0 and 1. Its nontrivial character
-- contributes 1 and −1; the trivial character contributes 1 twice.
C : Word 1 → Data.Bool.Base.Bool
C _ = true
one : Word 1
one _ = true

nontrivial : signed C one ≡ + 0
nontrivial = nonorthogonal-code C one one (λ _ → refl) (λ _ _ _ _ → refl) refl refl

trivial : signed C zero ≡ + 2
trivial = orthogonal C zero (λ _ _ → refl)
