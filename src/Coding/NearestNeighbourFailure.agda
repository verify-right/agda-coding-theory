{-# OPTIONS --safe --without-K #-}
-- Failure of a decoder that is proved to return a nearest codeword. The
-- code is any finite family of words code : Fin K → Vec Bool n (linearity
-- is not needed). Outcomes ω carry an arbitrary weight, a sent index and
-- an error; nothing about the error distribution is assumed. Then
--
--   Pr[decode ≠ sent] ≤ Σₖ Pr[k ≠ sent ∧ 2|e ∧ (c_sent ⊕ cₖ)| ≥ |c_sent ⊕ cₖ|],
--
-- the union bound behind the HQC specification's Proposition 6.1.3, here
-- without the binary-symmetric-channel model. Ties count as failures.
open import Algebra.Bundles using (CommutativeSemiring)
import Probability.Order as PO
module Coding.NearestNeighbourFailure {c ℓ} (R : CommutativeSemiring c ℓ) {ℓ′} (O : PO.Ordered R ℓ′) where

open import Data.Bool.Base using (Bool; true; false; not; _xor_; _∧_; _∨_; T)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base as ℕ using (ℕ; _*_; _≤ᵇ_)
import Data.Nat.Properties as NP
open import Data.Vec.Base using (Vec; zipWith)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (Σ; _,_)
open import Probability.Weights R using (Weights; Pr; sum)
open PO.Properties R O
open PO.Ordered O using (_≤_; ≤-trans)
open import Coding.NearestNeighbour

private
  any-intro : ∀ {J} (A : Fin J → Bool) j → A j ≡ true → any A ≡ true
  any-intro A zero e rewrite e = refl
  any-intro A (suc j) e with A zero
  ... | true = refl
  ... | false = any-intro (λ i → A (suc i)) j e

  T⇒true : ∀ {b} → T b → b ≡ true
  T⇒true {true} _ = refl

------------------------------------------------------------------------
-- General form: symbols of any type S with decidable equality and a
-- complete enumeration Fin K → S; received words of any type Y, read as
-- bit vectors by `bits`; codewords `word s`.

module Symbols {S Y : Set} {K n} (_≟S_ : DecidableEquality S) (enum : Fin K → S) (complete : ∀ s → Σ (Fin K) (λ k → enum k ≡ s))
  (word : S → Vec Bool n) (bits : Y → Vec Bool n) (decode : Y → S)
  (nearest : ∀ y s → distance (bits y) (word (decode y)) ℕ.≤ distance (bits y) (word s)) where

  -- Competitor enum k is at least as close as the sent word at ω.
  competes : ∀ {N} → (Fin N → S) → (Fin N → Vec Bool n) → Fin K → Fin N → Bool
  competes sent e k ω = let c = zipWith _xor_ (word (sent ω)) (word (enum k))
                        in not (does (enum k ≟S sent ω)) ∧ (weight false c ≤ᵇ 2 * meet (e ω) c)

  -- The received word at ω is the sent codeword plus the error e ω.
  failure-bound : ∀ {N} {w : Weights N} → Nonneg w → (sent : Fin N → S) (y : Fin N → Y) (e : Fin N → Vec Bool n) →
    (∀ ω → bits (y ω) ≡ zipWith _xor_ (word (sent ω)) (e ω)) →
    Pr w (λ ω → not (does (decode (y ω) ≟S sent ω))) ≤ sum (λ k → Pr w (competes sent e k))
  failure-bound nn sent y e channel = ≤-trans (Pr-mono nn included) (union-bound-many (competes sent e) nn)
    where
    included : ∀ ω → not (does (decode (y ω) ≟S sent ω)) ≡ true → any (λ k → competes sent e k ω) ≡ true
    included ω fail with complete (decode (y ω))
    ... | k , eq = any-intro (λ k → competes sent e k ω) k (∧-intro
          (subst (λ s → not (does (s ≟S sent ω)) ≡ true) (sym eq) fail)
          (T⇒true (NP.≤⇒≤ᵇ (at-least-as-close (word (sent ω)) (word (enum k)) (e ω)
            (subst (λ v → distance v (word (enum k)) ℕ.≤ distance v (word (sent ω))) (channel ω)
              (subst (λ s → distance (bits (y ω)) (word s) ℕ.≤ distance (bits (y ω)) (word (sent ω))) (sym eq)
                (nearest (y ω) (sent ω))))))))
      where
      ∧-intro : ∀ {a b} → a ≡ true → b ≡ true → (a ∧ b) ≡ true
      ∧-intro refl refl = refl

------------------------------------------------------------------------
-- Codewords indexed by Fin K, errors added to the sent codeword.

module _ {K n} (code : Fin K → Vec Bool n) (decode : Vec Bool n → Fin K)
  (nearest : ∀ y k → distance y (code (decode y)) ℕ.≤ distance y (code k)) where

  private
    module F = Symbols _≟_ (λ k → k) (λ k → k , refl) code (λ y → y) decode nearest

  received : ∀ {N} → (Fin N → Fin K) → (Fin N → Vec Bool n) → Fin N → Vec Bool n
  received sent e ω = zipWith _xor_ (code (sent ω)) (e ω)

  competes : ∀ {N} → (Fin N → Fin K) → (Fin N → Vec Bool n) → Fin K → Fin N → Bool
  competes = F.competes

  failure-bound : ∀ {N} {w : Weights N} → Nonneg w → (sent : Fin N → Fin K) (e : Fin N → Vec Bool n) →
    Pr w (λ ω → not (does (decode (received sent e ω) ≟ sent ω))) ≤ sum (λ k → Pr w (competes sent e k))
  failure-bound nn sent e = F.failure-bound nn sent (received sent e) e (λ _ → refl)
