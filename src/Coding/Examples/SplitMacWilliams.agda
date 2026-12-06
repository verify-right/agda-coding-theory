{-# OPTIONS --safe --without-K #-}
module Coding.Examples.SplitMacWilliams where

open import Data.Bool.Base using (Bool; true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Binary using (Word; zero)
import Coding.SplitCharacters as SC

full : Word 2 → Bool
full _ = true
module Example = SC.SplitCode 1 1 full (λ _ → refl) (λ _ _ _ _ → refl)

zero-in-dual : Example.D.dual zero ≡ true
zero-in-dual = refl

split-zero = Example.identity 0 0
split-one-zero = Example.identity 1 0
