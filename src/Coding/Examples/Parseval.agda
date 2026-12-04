{-# OPTIONS --safe --without-K #-}
-- Two measures on 𝔽₂²: P = (3, 1, 0, 0) and Q = (1, 1, 1, 1) on
-- 00, 01, 10, 11 (first bit is coordinate 0). Their difference d has
-- Σ|d| = 4 and Σ_u d̂(u)² = 4·Σ d² = 4·6 = 24 (`Parseval.parseval`), so
-- `l1-walsh` gives 4² = 16 ≤ 24.
module Coding.Examples.Parseval where

open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (ℤ; +_; _-_; ∣_∣; _*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Binary using (Word)
open import Coding.Krawtchouk using (total)
open import Coding.Parseval using (hat)

P Q d : Word 2 → ℤ
P w with w zero | w (suc zero)
... | false | false = + 3
... | false | true = + 1
... | true | _ = + 0
Q _ = + 1
d w = P w - Q w

l1 : total 2 (λ x → + ∣ d x ∣) ≡ + 4
l1 = refl

energy : total 2 (λ x → d x * d x) ≡ + 6
energy = refl

spectrum : total 2 (λ u → hat d u * hat d u) ≡ + 24
spectrum = refl
