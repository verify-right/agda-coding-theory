{-# OPTIONS --safe --cubical-compatible #-}
-- Hamming distance and weight on words of a fixed length over an alphabet
-- with decidable equality.
open import Relation.Binary.Definitions using (DecidableEquality)
module Coding.HammingDistance {a} {A : Set a} (_≟_ : DecidableEquality A) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
import Algebra.Properties.CommutativeSemigroup N.+-commutativeSemigroup as Plus
open import Data.Vec.Base using (Vec; []; _∷_; replicate)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

-- 0 if the symbols agree, 1 otherwise.
miss : A → A → ℕ
miss x y with x ≟ y
... | yes _ = 0
... | no  _ = 1

-- The number of positions at which two words differ.
distance : ∀ {n} → Vec A n → Vec A n → ℕ
distance [] [] = 0
distance (x ∷ xs) (y ∷ ys) = miss x y + distance xs ys

-- The number of positions different from z (usually the zero symbol).
weight : A → ∀ {n} → Vec A n → ℕ
weight z [] = 0
weight z (x ∷ xs) with x ≟ z
... | yes _ = weight z xs
... | no  _ = suc (weight z xs)

weight-distance : ∀ z {n} (u : Vec A n) → weight z u ≡ distance u (replicate n z)
weight-distance z [] = refl
weight-distance z (x ∷ xs) with x ≟ z
... | yes _ = weight-distance z xs
... | no  _ = cong suc (weight-distance z xs)

private
  miss-self : ∀ x → miss x x ≡ 0
  miss-self x with x ≟ x
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  miss-sym : ∀ x y → miss x y ≡ miss y x
  miss-sym x y with x ≟ y | y ≟ x
  ... | yes _ | yes _ = refl
  ... | no  _ | no  _ = refl
  ... | yes p | no ne = ⊥-elim (ne (sym p))
  ... | no ne | yes p = ⊥-elim (ne (sym p))

  miss-zero : ∀ x y → miss x y ≡ 0 → x ≡ y
  miss-zero x y h with x ≟ y
  ... | yes p = p

  miss-triangle : ∀ x y z → miss x y ≤ miss z x + miss z y
  miss-triangle x y z with x ≟ y | z ≟ x | z ≟ y
  ... | yes _ | _ | _ = z≤n
  ... | no ne | yes zx | yes zy = ⊥-elim (ne (trans (sym zx) zy))
  ... | no _ | yes _ | no _ = s≤s z≤n
  ... | no _ | no _ | yes _ = s≤s z≤n
  ... | no _ | no _ | no _ = s≤s z≤n

distance-self : ∀ {n} (u : Vec A n) → distance u u ≡ 0
distance-self [] = refl
distance-self (x ∷ u) = cong₂ _+_ (miss-self x) (distance-self u)

distance-sym : ∀ {n} (u v : Vec A n) → distance u v ≡ distance v u
distance-sym [] [] = refl
distance-sym (x ∷ u) (y ∷ v) = cong₂ _+_ (miss-sym x y) (distance-sym u v)

distance-zero : ∀ {n} (u v : Vec A n) → distance u v ≡ 0 → u ≡ v
distance-zero [] [] h = refl
distance-zero (x ∷ u) (y ∷ v) h =
  cong₂ _∷_ (miss-zero x y (N.m+n≡0⇒m≡0 _ h)) (distance-zero u v (N.m+n≡0⇒n≡0 (miss x y) h))

-- Two words are at most as far apart as the sum of their distances from a third.
triangle : ∀ {n} (u v w : Vec A n) → distance u v ≤ distance w u + distance w v
triangle [] [] [] = z≤n
triangle (x ∷ u) (y ∷ v) (z ∷ w) = subst (miss x y + distance u v ≤_)
  (Plus.medial (miss z x) (miss z y) (distance w u) (distance w v))
  (N.+-mono-≤ (miss-triangle x y z) (triangle u v w))

-- The usual form d(u, w) ≤ d(u, v) + d(v, w).
triangle′ : ∀ {n} (u v w : Vec A n) → distance u w ≤ distance u v + distance v w
triangle′ u v w = subst (distance u w ≤_) (cong (_+ distance v w) (distance-sym v u)) (triangle u w v)
