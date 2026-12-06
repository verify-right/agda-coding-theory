{-# OPTIONS --safe --without-K #-}
-- Distributional privacy of Shamir sharing over ℤ/7 with two nodes, 1
-- and 2, so two random coefficients. For the secrets 0 and 5, each of the
-- 49 share pairs comes from exactly one coefficient pair.
module Coding.Examples.ShamirPrivacy where

open import Data.Nat.Base using (ℕ; _%_)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m%n<n; m<n⇒m%n≡m)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<)
import Data.Fin.Properties as FP
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (_,_; _,′_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
import Modular.Ring 5 as Z
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite; fin; transport; vectors; module Map)
open import Polynomial.Newton Z.commutativeRing using (Units)

-- ℤ/p is finite: the residues 0, …, p − 1 represent every class once.
residues : Finite (CommutativeRing.setoid Z.commutativeRing)
residues = transport (fin Z.p) (λ x y → Z.normalize x NP.≟ Z.normalize y) toℕ class (λ {x} {y} → to {x} {y}) (λ {x} {y} → from {x} {y})
  where
  class : ℕ → Fin Z.p
  class y = fromℕ< (m%n<n y Z.p)

  small : ∀ (x : Fin Z.p) → toℕ x % Z.p ≡ toℕ x
  small x = m<n⇒m%n≡m (FP.toℕ<n x)

  to : ∀ {x y} → y % Z.p ≡ toℕ x % Z.p → class y ≡ x
  to {x} {y} e = FP.toℕ-injective (trans (FP.toℕ-fromℕ< (m%n<n y Z.p)) (trans e (small x)))

  from : ∀ {x y} → class y ≡ x → y % Z.p ≡ toℕ x % Z.p
  from {x} {y} refl = sym (trans (small (class y)) (FP.toℕ-fromℕ< (m%n<n y Z.p)))

open import Coding.ShamirPrivacy Z.commutativeRing residues using (shares; fibre-one)

private
  nodes : Vec ℕ 2
  nodes = 1 ∷ 2 ∷ []

  -- Inverses of the node differences 1 − 0, 2 − 0 and 2 − 1 modulo 7.
  units : Units (0 ∷ nodes)
  units = (λ { zero → 1 , refl ; (suc zero) → 4 , refl }) , (λ { zero → 1 , refl }) , (λ ()) , tt

  -- #{a : shares of s with coefficients a = y}.
  hits : ℕ → Vec ℕ 2 → ℕ
  hits s = Map.fibre (vectors residues 2) (vectors residues 2) (shares nodes s)

-- The share pair (3, 4) has one preimage for the secrets 0 and 5.
one-preimage : (hits 0 (3 ∷ 4 ∷ []) ,′ hits 5 (3 ∷ 4 ∷ [])) ≡ (1 ,′ 1)
one-preimage = refl

-- The theorem for every share pair.
every-pair : ∀ y → hits 5 y ≡ 1
every-pair = fibre-one nodes units 5
