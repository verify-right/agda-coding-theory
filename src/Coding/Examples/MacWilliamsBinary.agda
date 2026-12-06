{-# OPTIONS --safe --without-K #-}
module Coding.Examples.MacWilliamsBinary where

open import Data.Bool.Base using (true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Binary using (Word; zero)
open import Coding.Examples.SubspaceCharacters using (C; one)
import Coding.MacWilliamsBinary as MW

module Full = MW.Code C (λ _ → refl) (λ _ _ _ _ → refl)

-- The dual of the full one-bit code consists only of the zero word.
zero-in-dual : Full.dual zero ≡ true
zero-in-dual = refl
one-not-in-dual : Full.dual one ≡ false
one-not-in-dual = refl

-- Both sides of the weight-zero coefficient identity compute to two.
weight-zero = Full.identity 0
