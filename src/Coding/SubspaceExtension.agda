{-# OPTIONS --safe --without-K #-}
-- Binary subspace extension used by the generalized Gilbert argument.
-- A new coset avoids the forbidden differences when its representative
-- is outside the sum of the old code and the difference set.
-- Related to Lemma 3 of https://eprint.iacr.org/2025/648.
module Coding.SubspaceExtension where

open import Coding.Binary using (Word; _≐_; _⊞_; zero; module Law)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; cong₂)
open import Data.Bool.Properties using (xor-assoc; xor-comm; xor-same; xor-identityʳ)
import Algebra.Properties.CommutativeSemigroup Law.+-commutativeSemigroup as M

record Subspace {n} (C : Word n → Set) : Set where
  field
    contains-zero : C zero
    respects : ∀ {a b} → a ≐ b → C a → C b
    closed : ∀ {a b} → C a → C b → C (a ⊞ b)

module Extend {n} (C : Word n → Set) (S : Subspace C) (v : Word n) where
  open Subspace S

  Carrier : Word n → Set
  Carrier w = C w ⊎ Σ (Word n) (λ c → C c × w ≐ (c ⊞ v))

  private
    shifted : ∀ {a b} → C a → C b → Carrier ((a ⊞ v) ⊞ b)
    shifted {a} {b} ca cb = inj₂ ((a ⊞ b) , closed ca cb ,
      (λ i → trans (xor-comm (a i Law.+ v i) (b i))
        (trans (sym (xor-assoc (b i) (a i) (v i))) (cong (Law._+ v i) (xor-comm (b i) (a i))))))

  subspace : Subspace Carrier
  Subspace.contains-zero subspace = inj₁ contains-zero
  Subspace.respects subspace eq (inj₁ ca) = inj₁ (respects eq ca)
  Subspace.respects subspace eq (inj₂ (c , cc , wc)) = inj₂ (c , cc , λ i → trans (sym (eq i)) (wc i))
  Subspace.closed subspace (inj₁ ca) (inj₁ cb) = inj₁ (closed ca cb)
  Subspace.closed subspace {a} {b} (inj₂ (c , cc , ac)) (inj₁ cb) =
    Subspace.respects subspace (λ i → cong (Law._+ b i) (sym (ac i))) (shifted cc cb)
  Subspace.closed subspace {a} {b} (inj₁ ca) (inj₂ (c , cc , bc)) =
    Subspace.respects subspace (λ i → trans (cong (Law._+ a i) (sym (bc i))) (xor-comm (b i) (a i))) (shifted cc ca)
  Subspace.closed subspace {a} {b} (inj₂ (c , cc , ac)) (inj₂ (d , cd , bd)) = inj₁
    (respects (λ i → sym (trans (cong₂ Law._+_ (ac i) (bd i))
      (trans (M.medial (c i) (v i) (d i) (v i))
        (trans (cong ((c i Law.+ d i) Law.+_) (xor-same (v i))) (xor-identityʳ (c i Law.+ d i)))))) (closed cc cd))

  avoids : (D : Word n → Set) → (∀ {a b} → a ≐ b → D a → D b) →
    (∀ a → C a → D a → a ≐ zero) →
    ¬ (Σ (Word n) (λ c → C c × D (v ⊞ c))) →
    ∀ a → Carrier a → D a → a ≐ zero
  avoids D resp old outside a (inj₁ ca) da = old a ca da
  avoids D resp old outside a (inj₂ (c , cc , ac)) da = ⊥-elim
    (outside (c , cc , resp (λ i → trans (ac i) (xor-comm (c i) (v i))) da))

  includes : ∀ {a} → C a → Carrier a
  includes = inj₁

  new-vector : Carrier v
  new-vector = inj₂ (zero , contains-zero , λ i → Relation.Binary.PropositionalEquality.refl)

  proper : (D : Word n → Set) → (∀ {a b} → a ≐ b → D a → D b) → D zero →
    ¬ (Σ (Word n) (λ c → C c × D (v ⊞ c))) → ¬ C v
  proper D resp dz outside cv = outside (v , cv , resp (λ i → sym (xor-same (v i))) dz)
