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

------------------------------------------------------------------------
-- End-to-end GMD on the repetition code with the search decoder.
open import Data.Vec.Base using (Vec; replicate)
open import Data.List.Base using (List)
import Data.List.Base as L
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (_<_; s≤s; z≤n)
open import Coding.UniqueDecoding _≟_ using (module Code)
open import Coding.HammingDistance _≟_ using (distance)
open import Coding.ErrorsErasuresSearch _≟_ using (module Search)
open import Coding.ErrorsErasures _≟_ using (module GMD)

encode : Bool → Vec Bool 3
encode b = replicate 3 b

far : Code.DistanceAtLeast encode 3
far false false _ = refl
far true true _ = refl
far false true (s≤s (s≤s (s≤s ())))
far true false (s≤s (s≤s (s≤s ())))

open Search encode 3 far (false L.∷ true L.∷ L.[]) (λ { false → here refl ; true → there (here refl) })
open GMD encode 3 far decode complete using (gmd)

-- Reliabilities (0, 0, 1), Q = 1: GMD returns 111.
gmd-example : gmd 1 ρ r ≡ just true
gmd-example = refl
