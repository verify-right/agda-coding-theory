{-# OPTIONS --safe --without-K #-}
-- Over GF(2), the Hamming distance of two words is the weight of their sum.
module Coding.BinaryDistance where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Bool.Properties using (_≟_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith; tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Coding.HammingDistance _≟_ public
open import Coding.Binary using (Word; _⊞_)

xor-weight : ∀ {n} (u v : Vec Bool n) → weight false (zipWith _xor_ u v) ≡ distance u v
xor-weight [] [] = refl
xor-weight (false ∷ u) (false ∷ v) = xor-weight u v
xor-weight (true  ∷ u) (true  ∷ v) = xor-weight u v
xor-weight (false ∷ u) (true  ∷ v) = cong suc (xor-weight u v)
xor-weight (true  ∷ u) (false ∷ v) = cong suc (xor-weight u v)

-- The same for words given as functions Fin n → Bool, as in Coding.Binary.
word-weight : ∀ {n} (a b : Word n) → weight false (tabulate (a ⊞ b)) ≡ distance (tabulate a) (tabulate b)
word-weight {zero} a b = refl
word-weight {suc n} a b with a F.zero | b F.zero
... | false | false = word-weight (λ i → a (F.suc i)) (λ i → b (F.suc i))
... | true  | true  = word-weight (λ i → a (F.suc i)) (λ i → b (F.suc i))
... | false | true  = cong suc (word-weight (λ i → a (F.suc i)) (λ i → b (F.suc i)))
... | true  | false = cong suc (word-weight (λ i → a (F.suc i)) (λ i → b (F.suc i)))
