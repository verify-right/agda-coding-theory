{-# OPTIONS --safe --without-K #-}
-- Shamir sharing over ℤ/7 with threshold 2: secret 5, coefficient 2, so
-- the dealer polynomial is 5 + 2X.
module Coding.Examples.Shamir where

open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; map; replicate)
open import Data.List.Base using (upTo)
open import Data.Product.Base using (_,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (count)
import Modular.Ring 5 as Z
open import Coding.Shamir Z.commutativeRing
open import Polynomial.Newton Z.commutativeRing using (Units)

private
  three : Vec ℕ 3
  three = 1 ∷ 2 ∷ 3 ∷ []

  indices : Vec (Fin 3) 3
  indices = zero ∷ suc zero ∷ suc (suc zero) ∷ []

-- Shares at the nodes 1, 2, 3: 5 + 2·1, 5 + 2·2, 5 + 2·3 mod 7.
shares : map (λ i → Z.normalize (share 5 (2 ∷ []) three i)) indices ≡ 0 ∷ 2 ∷ 4 ∷ []
shares = refl

-- Any two shares recover the secret; here those at the nodes 2 and 3,
-- with 1 = (3 − 2)⁻¹ supplied.
private
  units : Units (2 ∷ 3 ∷ [])
  units = (λ { zero → 1 , refl }) , (λ ()) , tt

recovered : Z.normalize (reconstruct (2 ∷ 3 ∷ []) units (λ { zero → 2 ; (suc zero) → 4 })) ≡ 5
recovered = refl

-- One share (node 3) reveals nothing: for every secret s and value y,
-- exactly one coefficient a ∈ ℤ/7 gives s + 3a = y.
private
  preimages : ℕ → ℕ → ℕ
  preimages s y = count (λ a → Z.normalize (share s (a ∷ []) (3 ∷ []) zero) ≡ᵇ y) (upTo 7)

  values : Vec ℕ 7
  values = 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ []

perfect : map (λ s → map (preimages s) values) values ≡ replicate 7 (replicate 7 1)
perfect = refl
