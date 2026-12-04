{-# OPTIONS --safe --cubical-compatible #-}
-- Hamming distance and weight on words of a fixed length over an alphabet
-- with decidable equality.
open import Relation.Binary.Definitions using (DecidableEquality)
module Coding.HammingDistance {a} {A : Set a} (_≟_ : DecidableEquality A) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Product.Base using (_×_; _,_)
open import Function.Base using (_∘_)
open import Relation.Nullary.Decidable using (Dec)
import Data.Nat.Properties as N
import Algebra.Properties.CommutativeSemigroup N.+-commutativeSemigroup as Plus
open import Data.Vec.Base using (Vec; []; _∷_; replicate)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; trans; sym; subst)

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

-- A word between u and v: it copies v at the first a positions where u
-- and v differ, and u elsewhere. If d(u, v) ≤ a + b, it is within a of u
-- and within b of v (`between-split`). So a decoder that corrects t
-- errors forces minimum distance at least 2t + 1 (`UniqueDecoding`).
private
  pick : ∀ {x y : A} → Dec (x ≡ y) → ℕ → A
  pick {x} (yes _) a = x
  pick {x} (no _) zero = x
  pick {y = y} (no _) (suc a) = y

  rest : ∀ {x y : A} → Dec (x ≡ y) → ℕ → ℕ
  rest (yes _) a = a
  rest (no _) zero = zero
  rest (no _) (suc a) = a

  miss-yes : ∀ {x y} → x ≡ y → miss x y ≡ 0
  miss-yes {x} refl = miss-self x

  miss-no : ∀ {x y} → x ≢ y → miss x y ≡ 1
  miss-no {x} {y} x≢y with x ≟ y
  ... | yes p = ⊥-elim (x≢y p)
  ... | no _ = refl

  -- One step of the split, for any continuation bt with the split property.
  split-step : ∀ {x y} (d : Dec (x ≡ y)) a b {n} D (bt : ℕ → Vec A n) (u v : Vec A n) →
    (∀ a b → D ≤ a + b → distance (bt a) u ≤ a × distance (bt a) v ≤ b) → miss x y + D ≤ a + b →
    miss (pick d a) x + distance (bt (rest d a)) u ≤ a × miss (pick d a) y + distance (bt (rest d a)) v ≤ b
  split-step {x} (yes refl) a b D bt u v ih h =
    let l , r = ih a b (subst (λ m → m + D ≤ a + b) (miss-yes refl) h)
    in subst (_≤ a) (cong (_+ distance (bt a) u) (sym (miss-self x))) l , subst (_≤ b) (cong (_+ distance (bt a) v) (sym (miss-self x))) r
  split-step {x} (no x≢y) zero zero D bt u v ih h with () ← N.≤-trans (N.≤-reflexive (cong (_+ D) (sym (miss-no x≢y)))) h
  split-step {x} {y} (no x≢y) zero (suc b) D bt u v ih h =
    let l , r = ih zero b (N.≤-pred (subst (λ m → m + D ≤ suc b) (miss-no x≢y) h))
    in subst (_≤ 0) (cong (_+ distance (bt 0) u) (sym (miss-self x))) l , subst (_≤ suc b) (cong (_+ distance (bt 0) v) (sym (miss-no x≢y))) (s≤s r)
  split-step {x} {y} (no x≢y) (suc a) b D bt u v ih h =
    let l , r = ih a b (N.≤-pred (subst (λ m → m + D ≤ suc a + b) (miss-no x≢y) h))
    in subst (_≤ suc a) (cong (_+ distance (bt a) u) (sym (miss-no (x≢y ∘ sym)))) (s≤s l) , subst (_≤ b) (cong (_+ distance (bt a) v) (sym (miss-self y))) r

between : ℕ → ∀ {n} → Vec A n → Vec A n → Vec A n
between a [] [] = []
between a (x ∷ u) (y ∷ v) = pick (x ≟ y) a ∷ between (rest (x ≟ y) a) u v

between-split : ∀ a b {n} (u v : Vec A n) → distance u v ≤ a + b →
  distance (between a u v) u ≤ a × distance (between a u v) v ≤ b
between-split a b [] [] h = z≤n , z≤n
between-split a b (x ∷ u) (y ∷ v) h =
  split-step (x ≟ y) a b (distance u v) (λ a → between a u v) u v (λ a b → between-split a b u v) h
