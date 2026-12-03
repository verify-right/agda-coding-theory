{-# OPTIONS --safe --without-K #-}
-- The repetition code {000, 111} with majority decoding, over all eight
-- error patterns with unit weights. Decoding fails for the four patterns
-- of weight ≥ 2, and the competitor bound counts exactly these four.
module Coding.Examples.NearestNeighbour where

open import Data.Bool.Base using (Bool; true; false; not)
open import Relation.Nullary.Decidable using (does)
open import Data.Fin.Properties using (_≟_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Vec.Base using (Vec; []; _∷_; replicate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Product.Base using (_,′_)
import Probability.Counting as Count
open import Coding.NearestNeighbour using (distance)
open import Coding.NearestNeighbourFailure NP.+-*-commutativeSemiring Count.ordered

code : Fin 2 → Vec Bool 3
code zero = replicate 3 false
code (suc zero) = replicate 3 true

majority : Vec Bool 3 → Fin 2
majority (true ∷ true ∷ _ ∷ []) = suc zero
majority (true ∷ false ∷ c ∷ []) = if c
  where if : Bool → Fin 2
        if true = suc zero
        if false = zero
majority (false ∷ true ∷ c ∷ []) = if c
  where if : Bool → Fin 2
        if true = suc zero
        if false = zero
majority (false ∷ false ∷ _ ∷ []) = zero

nearest : ∀ y k → distance y (code (majority y)) ≤ distance y (code k)
nearest (true ∷ true ∷ true ∷ []) zero = z≤n
nearest (true ∷ true ∷ true ∷ []) (suc zero) = z≤n
nearest (true ∷ true ∷ false ∷ []) zero = s≤s z≤n
nearest (true ∷ true ∷ false ∷ []) (suc zero) = s≤s z≤n
nearest (true ∷ false ∷ true ∷ []) zero = s≤s z≤n
nearest (true ∷ false ∷ true ∷ []) (suc zero) = s≤s z≤n
nearest (true ∷ false ∷ false ∷ []) zero = s≤s z≤n
nearest (true ∷ false ∷ false ∷ []) (suc zero) = s≤s z≤n
nearest (false ∷ true ∷ true ∷ []) zero = s≤s z≤n
nearest (false ∷ true ∷ true ∷ []) (suc zero) = s≤s z≤n
nearest (false ∷ true ∷ false ∷ []) zero = s≤s z≤n
nearest (false ∷ true ∷ false ∷ []) (suc zero) = s≤s z≤n
nearest (false ∷ false ∷ true ∷ []) zero = s≤s z≤n
nearest (false ∷ false ∷ true ∷ []) (suc zero) = s≤s z≤n
nearest (false ∷ false ∷ false ∷ []) zero = z≤n
nearest (false ∷ false ∷ false ∷ []) (suc zero) = z≤n

-- Error pattern ω ∈ Fin 8 is the binary expansion of ω.
pattern′ : Fin 8 → Vec Bool 3
pattern′ zero = false ∷ false ∷ false ∷ []
pattern′ (suc zero) = false ∷ false ∷ true ∷ []
pattern′ (suc (suc zero)) = false ∷ true ∷ false ∷ []
pattern′ (suc (suc (suc zero))) = false ∷ true ∷ true ∷ []
pattern′ (suc (suc (suc (suc zero)))) = true ∷ false ∷ false ∷ []
pattern′ (suc (suc (suc (suc (suc zero))))) = true ∷ false ∷ true ∷ []
pattern′ (suc (suc (suc (suc (suc (suc zero)))))) = true ∷ true ∷ false ∷ []
pattern′ (suc (suc (suc (suc (suc (suc (suc zero))))))) = true ∷ true ∷ true ∷ []

sent : Fin 8 → Fin 2
sent _ = zero

failures-and-bound : (Count.Pr (λ _ → 1) (λ ω → not (does (majority (received code majority nearest sent pattern′ ω) ≟ zero)))
                     ,′ Count.sum (λ k → Count.Pr (λ _ → 1) (competes code majority nearest sent pattern′ k))) ≡ (4 ,′ 4)
failures-and-bound = refl

bound : _ ≤ _
bound = failure-bound code majority nearest (Count.nonneg (λ _ → 1)) sent pattern′
