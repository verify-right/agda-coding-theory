{-# OPTIONS --safe --without-K #-}
-- F₂[Z/7]: a = 1 + x + x², b = 1 + x + x³, common support {0, 1}, u = 2.
-- a·b = 1 + x⁴ + x⁵ (the pairs (0,1), (1,0) cancel at x), so
-- wt(a·b) = 3 ≤ 3·3 − 2·1 = 7, as `Coding.ProductWeight.product-weight` states.
module Coding.Examples.ProductWeight where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; #_)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; allFin)
open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_)
import Data.Nat.Base
import Probability.FixedWeight
open import Data.Nat.DivMod using (_mod_)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

_⊕_ : Fin 7 → Fin 7 → Fin 7
i ⊕ j = (toℕ i + toℕ j) mod 7

open import Coding.ProductWeight _≟_ (allFin 7) _⊕_ (λ i j → cong (_mod 7) (N.+-comm (toℕ i) (toℕ j)))

a b : Fin 7 → Bool
a i = toℕ i Data.Nat.Base.<ᵇ 3
b zero = true
b (suc zero) = true
b (suc (suc (suc zero))) = true
b _ = false

once : ∀ x → Probability.FixedWeight.total (is x) (allFin 7) ≡ 1
once zero = refl
once (suc zero) = refl
once (suc (suc zero)) = refl
once (suc (suc (suc zero))) = refl
once (suc (suc (suc (suc zero)))) = refl
once (suc (suc (suc (suc (suc zero))))) = refl
once (suc (suc (suc (suc (suc (suc zero)))))) = refl


weight-ab : product a b once ≡ 3
weight-ab = refl

bound : product a b once + 2 * 2 ≤ 3 * 3 + 2
bound = product-weight a b once
