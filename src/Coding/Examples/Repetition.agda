{-# OPTIONS --safe --cubical-compatible #-}
-- The binary repetition code of length 3 has minimum distance 3, so the
-- majority decoder corrects one error.
module Coding.Examples.Repetition where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Bool.Properties using (_≟_)
open import Data.Nat.Base using (_≤_; s≤s)
open import Data.Nat.Properties using (_≤?_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Nullary.Decidable using (Dec; from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.UniqueDecoding _≟_

encode : Bool → Vec Bool 3
encode b = b ∷ b ∷ b ∷ []

open Code encode

separated : DistanceAtLeast 3
separated false false _ = refl
separated true true _ = refl
separated false true (s≤s (s≤s (s≤s ())))
separated true false (s≤s (s≤s (s≤s ())))

majority : Vec Bool 3 → Bool
majority (false ∷ false ∷ _ ∷ []) = false
majority (true ∷ true ∷ _ ∷ []) = true
majority (_ ∷ _ ∷ c ∷ []) = c

private
  word : Bool → Bool → Bool → Vec Bool 3
  word a b c = a ∷ b ∷ c ∷ []

  check : ∀ a b c x → Dec (distance (word a b c) (encode (majority (word a b c))) ≤ distance (word a b c) (encode x))
  check a b c x = _ ≤? _

  nearest′ : ∀ a b c x → distance (word a b c) (encode (majority (word a b c))) ≤ distance (word a b c) (encode x)
  nearest′ false false false false = from-yes (check false false false false)
  nearest′ false false false true = from-yes (check false false false true)
  nearest′ false false true false = from-yes (check false false true false)
  nearest′ false false true true = from-yes (check false false true true)
  nearest′ false true false false = from-yes (check false true false false)
  nearest′ false true false true = from-yes (check false true false true)
  nearest′ false true true false = from-yes (check false true true false)
  nearest′ false true true true = from-yes (check false true true true)
  nearest′ true false false false = from-yes (check true false false false)
  nearest′ true false false true = from-yes (check true false false true)
  nearest′ true false true false = from-yes (check true false true false)
  nearest′ true false true true = from-yes (check true false true true)
  nearest′ true true false false = from-yes (check true true false false)
  nearest′ true true false true = from-yes (check true true false true)
  nearest′ true true true false = from-yes (check true true true false)
  nearest′ true true true true = from-yes (check true true true true)

-- Majority is a nearest-codeword decoder (checked on all 16 cases).
nearest : ∀ w x → distance w (encode (majority w)) ≤ distance w (encode x)
nearest (a ∷ b ∷ c ∷ []) = nearest′ a b c

corrects-one : ∀ w x → distance w (encode x) ≤ 1 → majority w ≡ x
corrects-one = Radius.nearest-correct 1 separated majority nearest

example : majority (true ∷ false ∷ true ∷ []) ≡ true
example = refl
