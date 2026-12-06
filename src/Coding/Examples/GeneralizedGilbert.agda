{-# OPTIONS --safe --without-K #-}
-- Two-bit errors may change only the second coordinate. The constructed
-- code has two words and attains the generalized Gilbert bound exactly.
module Coding.Examples.GeneralizedGilbert where

open import Coding.Binary using (Word; zero)
open import Data.Bool.Base using (false)
import Data.Bool.Properties as B
import Data.Fin.Base as F
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
import Coding.GeneralizedGilbert as GV

E : Word 2 → Set
E a = a F.zero ≡ false

module Bound = GV E (λ a → B._≟_ (a F.zero) false)
  (λ eq p → trans (sym (eq F.zero)) p) zero refl

code-size : Bound.code-size ≡ 2
code-size = refl

difference-size : Bound.difference-size ≡ 2
difference-size = refl
