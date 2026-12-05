{-# OPTIONS --safe --without-K #-}
-- Repetition code {000, 111}, d = 3, received r = 001 (arXiv:2603.20156
-- GMD discussion). Two GMD trials both pass their radius check but return
-- different codewords:
--   * no erasures: 000 has 2·1 + 0 = 2 < 3;
--   * erase positions 0 and 1: 111 has 2·0 + 2 = 2 < 3.
-- So "some trial passes its check" does not determine the output; a
-- selection rule is needed. With reliabilities (0, 0, 1) only 111 has
-- weighted distance below 3 (`Weighted.unique`).
module Coding.Examples.ErrorsErasures where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Bool.Properties using (_≟_)
open import Data.Nat.Base using (_+_)
open import Data.Vec.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.ErrorsErasures _≟_ using (errors; size)

r = false ∷ false ∷ true ∷ []
c₀ = false ∷ false ∷ false ∷ []
c₁ = true ∷ true ∷ true ∷ []
none = false ∷ false ∷ false ∷ []
first-two = true ∷ true ∷ false ∷ []

hard-trial : errors none r c₀ + errors none r c₀ + size none ≡ 2
hard-trial = refl

erasure-trial : errors first-two r c₁ + errors first-two r c₁ + size first-two ≡ 2
erasure-trial = refl

-- Reliabilities (0, 0, 1), Q = 1: only 111 passes the weighted test W < 3.
open import Coding.ErrorsErasures _≟_ using (weighted)
open import Data.Nat.Base using (ℕ)
ρ = 0 ∷ 0 ∷ 1 ∷ []

weighted-000 : weighted 1 ρ r c₀ ≡ 4
weighted-000 = refl

weighted-111 : weighted 1 ρ r c₁ ≡ 2
weighted-111 = refl

-- Threshold h = 1 erases {j : ρⱼ < 1} = positions 0, 1: the trial that
-- finds 111 (`complete`).
open import Coding.ErrorsErasures _≟_ using (mask; budget)
threshold-1 : mask 1 ρ ≡ first-two
threshold-1 = refl
threshold-budget : budget (mask 1 ρ) r c₁ ≡ 2
threshold-budget = refl
