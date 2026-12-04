{-# OPTIONS --safe --without-K #-}
-- Distributional privacy of Shamir secret sharing over a finite ring.
--
-- With k nonzero, pairwise distinct nodes (unit differences, `Units`),
-- the map a ↦ (shares of s with coefficients a) on R^k is injective
-- (`Coding.Shamir.simulate-unique`) and hits every share vector
-- (`simulate-shares`). So every share vector has exactly one preimage, and
--   Σ_a h(shares s a) = Σ_y h(y)          (`uniform-shares`)
-- for every h that respects the ring's equivalence: for uniform random
-- coefficients the k shares are uniform on R^k, whatever the secret.
-- In particular any two secrets give the same share distribution
-- (`secret-independent`). This is the perfect privacy of Shamir,
-- "How to share a secret", CACM 22(11), 1979,
-- https://doi.org/10.1145/359168.359176.
--
-- The ring is finite in the sense of `Probability.Finite`: a list of
-- representatives and decidable equivalence.
open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (Finite)
module Coding.ShamirPrivacy {ℓ} (R : CommutativeRing 0ℓ ℓ) (FR : Finite (CommutativeRing.setoid R)) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as NP
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; _∷_; lookup; tabulate)
import Data.Vec.Properties as VP
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Coding.Shamir R using (share; simulate; simulate-shares; simulate-unique)
open import Polynomial.Newton R using (Units; eval-cong)
open import Probability.Finite using (vectors; sum; Respects; module Map)

-- The k shares of s with coefficients a at the nodes xs.
shares : ∀ {k} → Vec Carrier k → Carrier → Vec Carrier k → Vec Carrier k
shares xs s a = tabulate (share s a xs)

private
  _≋_ : ∀ {k} → Vec Carrier k → Vec Carrier k → Set ℓ
  _≋_ = PW.Pointwise _≈_

  from-lookup : ∀ {k} {u v : Vec Carrier k} → (∀ i → lookup u i ≈ lookup v i) → u ≋ v
  from-lookup {u = u} {v} h = P.subst₂ _≋_ (VP.tabulate∘lookup u) (VP.tabulate∘lookup v) (PW.tabulate⁺ h)

  at : ∀ {k} (xs : Vec Carrier k) s a i → lookup (shares xs s a) i ≡ share s a xs i
  at xs s a i = VP.lookup∘tabulate (share s a xs) i

module _ {k} (xs : Vec Carrier k) (units : Units (0# ∷ xs)) (s : Carrier) where
  private
    V = vectors FR k
    open Map V V (shares xs s) using (fibre; uniform; module Injective)

    shares-cong : ∀ {a a′} → a ≋ a′ → shares xs s a ≋ shares xs s a′
    shares-cong {a} {a′} a≋a′ = PW.tabulate⁺ (λ i → eval-cong (s ∷ a) (s ∷ a′) same (lookup xs i))
      where
      same : ∀ j → lookup (s ∷ a) j ≈ lookup (s ∷ a′) j
      same F.zero = refl
      same (F.suc j) = PW.lookup a≋a′ j

    -- Both coefficient vectors are the simulated ones for the same shares.
    injective : ∀ {a a′} → shares xs s a ≋ shares xs s a′ → a ≋ a′
    injective {a} {a′} e = from-lookup (λ i → trans (sym (simulate-unique xs units s a y own i)) (simulate-unique xs units s a′ y other i))
      where
      y = lookup (shares xs s a)
      own : ∀ i → share s a xs i ≈ y i
      own i = reflexive (P.sym (at xs s a i))
      other : ∀ i → share s a′ xs i ≈ y i
      other i = trans (reflexive (P.sym (at xs s a′ i))) (sym (PW.lookup e i))

    open Injective shares-cong injective using (fibre-at)

  -- Every share vector has exactly one coefficient vector.
  fibre-one : ∀ y → fibre y ≡ 1
  fibre-one y = fibre-at (simulate xs units s (lookup y)) y
    (from-lookup (λ i → trans (reflexive (at xs s (simulate xs units s (lookup y)) i)) (simulate-shares xs units s (lookup y) i)))

  uniform-shares : ∀ h → Respects V h → sum V (λ a → h (shares xs s a)) ≡ sum V h
  uniform-shares h resp = P.trans (uniform 1 fibre-one h resp) (NP.+-identityʳ (sum V h))

-- The share distribution does not depend on the secret.
secret-independent : ∀ {k} (xs : Vec Carrier k) (units : Units (0# ∷ xs)) s s′ h → Respects (vectors FR k) h →
  sum (vectors FR k) (λ a → h (shares xs s a)) ≡ sum (vectors FR k) (λ a → h (shares xs s′ a))
secret-independent xs units s s′ h resp = P.trans (uniform-shares xs units s h resp) (P.sym (uniform-shares xs units s′ h resp))
