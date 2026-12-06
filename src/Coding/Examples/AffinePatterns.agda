{-# OPTIONS --safe --without-K #-}
-- Membership patterns of three affine words of RM(1,3) over 𝔽₂³:
-- c₁ = x₁, c₂ = x₁ + x₂, c₃ = x₂ + 1. The map x ↦ Ax + b has rank 2,
-- so each pattern in b + im A occurs 2^(3−2) = 2 times and the other
-- four patterns never (`Coding.AffineFibres.shift`).
module Coding.Examples.AffinePatterns where

open import Data.Bool.Base using (Bool; true; false; _xor_; not; _∧_)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_; map; concatMap; length; filterᵇ)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (does)
open import Data.Bool.Properties using (_≟_)

Pattern = Bool × Bool × Bool

points : List (Bool × Bool × Bool)
points = concatMap (λ a → concatMap (λ b → map (λ c → a , b , c) (false ∷ true ∷ [])) (false ∷ true ∷ [])) (false ∷ true ∷ [])

pattern-of : Bool × Bool × Bool → Pattern
pattern-of (x₁ , x₂ , x₃) = x₁ , (x₁ xor x₂) , not x₂

same : Pattern → Pattern → Bool
same (a , b , c) (a′ , b′ , c′) = does (a ≟ a′) ∧ does (b ≟ b′) ∧ does (c ≟ c′)

occurrences : Pattern → ℕ
occurrences p = length (filterᵇ (λ x → same (pattern-of x) p) points)

table : map occurrences points ≡ 0 ∷ 2 ∷ 2 ∷ 0 ∷ 2 ∷ 0 ∷ 0 ∷ 2 ∷ []
table = refl
