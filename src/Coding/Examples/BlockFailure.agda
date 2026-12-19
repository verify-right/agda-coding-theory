{-# OPTIONS --safe --without-K #-}
-- Three blocks of the code {00, 11} with domain {00, 10}, decoded
-- deterministically (success weight 1 on the domain, failure weight 1 off
-- it), and a fourth block of length 1 that always succeeds. For each total
-- weight W, the coefficient formula `shells` (summed over j ≤ 1) equals the
-- number of words of weight W with at most one failing block, counted
-- directly.
module Coding.Examples.BlockFailure where

open import Data.Nat.Base using (ℕ; _+_; _≤ᵇ_; _≡ᵇ_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.List.Base using (List; []; _∷_; map; upTo)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (Vector; weight; vectors; count)
open import Coding.BlockFailure +-*-commutativeSemiring

-- 00 and 10 are decoded correctly.
decode : Vector 2 → ℕ Data.Product.Base.× ℕ
decode v = if v (Data.Fin.Base.suc Data.Fin.Base.zero) then (0 , 1) else (1 , 0)
  where import Data.Fin.Base

always : Vector 1 → ℕ Data.Product.Base.× ℕ
always _ = (1 , 0)

lengths : List Block
lengths = bits 2 ∷ bits 2 ∷ bits 2 ∷ bits 1 ∷ []

decoders : Decoders lengths
decoders = decode , decode , decode , always , _

-- Words of weight W with at most one failing block, counted directly.
direct : ℕ → ℕ
direct W = count (λ v → (tweight {lengths} v ≡ᵇ W) ∧ (failures v ≤ᵇ 1)) (tuples lengths)
  where
  failures : Tuple lengths → ℕ
  failures (a , b , c , d , _) = Data.Product.Base.proj₂ (decode a) + Data.Product.Base.proj₂ (decode b) + Data.Product.Base.proj₂ (decode c)

agree : map (λ W → sumTo (shells lengths decoders W) 1) (upTo 8) ≡ map direct (upTo 8)
agree = refl
