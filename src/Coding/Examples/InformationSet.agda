{-# OPTIONS --safe --without-K #-}
-- The binary parity code (a, b) ↦ (a, b, a + b) is MDS with K = 2: any two
-- positions determine the message. On the positions s = {0, 2}, every
-- word agrees with exactly one codeword, and the symbols (w₀, w₂) of a
-- uniform codeword are uniform:
--   2 · #{m : enc(m)₀ = 1, enc(m)₂ = 0} = #{w : w₀ = 1, w₂ = 0} = 2.
module Coding.Examples.InformationSet where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Fin.Properties as FP
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.List.Base using (List; map; _∷_; [])
open import Data.Product.Base using (_,′_)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Finite using (fin; vectors; sum; elements)
open import Coding.InformationSet (fin 2) using (W; module Agreement)

xor : Fin 2 → Fin 2 → Fin 2
xor zero b = b
xor (suc zero) zero = suc zero
xor (suc zero) (suc zero) = zero

enc : Vec (Fin 2) 2 → Vec (Fin 2) 3
enc (a ∷ b ∷ []) = a ∷ b ∷ xor a b ∷ []

s : Vec Bool 3
s = true ∷ false ∷ true ∷ []

open Agreement (vectors (fin 2) 2) enc s using (N)

-- Every one of the eight words agrees with exactly one codeword on s.
one-each : map N (elements (W 3)) ≡ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []
one-each = refl

-- E(w) = [w₀ = 1 and w₂ = 0].
private
  E : Vec (Fin 2) 3 → ℕ
  E w = if does (lookup w zero FP.≟ suc zero) ∧ does (lookup w (suc (suc zero)) FP.≟ zero) then 1 else 0

uniform : (2 * sum (vectors (fin 2) 2) (λ m → E (enc m)) ,′ sum (W 3) E) ≡ (2 ,′ 2)
uniform = refl
