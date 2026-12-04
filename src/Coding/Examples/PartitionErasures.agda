{-# OPTIONS --safe --without-K #-}
-- Three positions, one erasure. States (wrong?, reliability):
--   s  = (wrong, 5), (correct, 1), (correct, 7): keys 15, 4, 23; the
--        correct position 1 is erased and one wrong position is kept;
--   s₀ = (wrong, 0), (correct, 1), (correct, 7): the wrong position is now
--        the least reliable and is erased, so no wrong position is kept.
-- s₀ is better than s in the state order, and indeed 0 ≤ 1.
module Coding.Examples.PartitionErasures where

open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (_≤_)
open import Data.Product.Base using (_,_; _,′_)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Fin.Base using (zero; suc)
open import Data.Nat.Base using (z≤n; s≤s)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.PartitionErasures
import Data.Vec.Base

s s₀ : Data.Vec.Base.Vec State 3
s = (true , 5) ∷ (false , 1) ∷ (false , 7) ∷ []
s₀ = (true , 0) ∷ (false , 1) ∷ (false , 7) ∷ []

counts : (kept-errors 1 s ,′ kept-errors 1 s₀) ≡ (1 ,′ 0)
counts = refl

better : ∀ i → Data.Vec.Base.lookup s₀ i ⊑ Data.Vec.Base.lookup s i
better zero = wrong z≤n
better (suc zero) = correct (s≤s z≤n)
better (suc (suc zero)) = correct (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))

monotone : kept-errors 1 s₀ ≤ kept-errors 1 s
monotone = kept-errors-mono 1 s₀ s better
