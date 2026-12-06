{-# OPTIONS --safe --without-K #-}
-- A threshold decoder compares distances to distinct codewords. Tied
-- codewords occupy two places in the order statistics. See Lemma 1 and
-- Theorem 2 of https://eprint.iacr.org/2026/656.
module Coding.ReliabilityMargin where

open import Data.Nat.Base as Nat using (ℕ; suc; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Integer.Base as Z using (ℤ; _⊖_; +_; -_; 0ℤ; +≤+; +<+)
import Data.Integer.Properties as I
open import Data.Maybe.Base as M using (Maybe; just; nothing)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.Definitions using (DecidableEquality)

record Distances (A : Set) : Set where
  field
    dist : A → ℕ
    winner : A
    nearest : ∀ a → dist winner Nat.≤ dist a
    rival : A → A
    different : ∀ a → rival a ≢ a
    runner-up : ∀ a b → b ≢ a → dist (rival a) Nat.≤ dist b

  margin : A → ℤ
  margin a = dist (rival a) ⊖ dist a

  reliability = margin winner

  wrong-min : ∀ a → winner ≢ a → dist (rival a) ≡ dist winner
  wrong-min a ne = N.≤-antisym (runner-up a winner ne) (nearest _)

  wrong-sign : ∀ a → winner ≢ a → margin a Z.≤ 0ℤ
  wrong-sign a ne rewrite wrong-min a ne = subst (λ z → (dist winner ⊖ dist a) Z.≤ z) (I.n⊖n≡0 (dist a)) (I.⊖-monoˡ-≤ (dist a) (nearest a))

  wrong-gap : ∀ a → winner ≢ a → reliability Z.≤ - margin a
  wrong-gap a ne rewrite wrong-min a ne = subst (_ Z.≤_) (I.⊖-swap (dist a) (dist winner))
    (I.⊖-monoˡ-≤ (dist winner) (runner-up winner a (λ eq → ne (sym eq))))

  partial : ℕ → Maybe A
  partial t with + t I.≤? reliability
  ... | yes _ = just winner
  ... | no _ = nothing

-- The argument t encodes the strictly positive threshold suc t.
envelope : ℕ → ℤ → ℕ
envelope t g with + suc t I.≤? g
... | yes _ = 0
... | no _ with g I.≤? - (+ suc t)
...   | yes _ = 2
...   | no _ = 1

cost : ∀ {A : Set} → DecidableEquality A → A → Maybe A → ℕ
cost eq a nothing = 1
cost eq a (just b) with eq b a
... | yes _ = 0
... | no _ = 2

module _ {A} (eq : DecidableEquality A) (p : Distances A) where
  open Distances p

  margin-bound : ∀ t a → cost eq a (partial (suc t)) Nat.≤ envelope t (margin a)
  margin-bound t a with eq winner a
  ... | yes refl with + suc t I.≤? reliability
  ...   | yes ok with eq winner winner
  ...     | yes _ = z≤n
  ...     | no ne = ⊥-elim (ne refl)
  margin-bound t a | yes refl | no low with reliability I.≤? - (+ suc t)
  ...     | yes _ = s≤s z≤n
  ...     | no _ = N.≤-refl
  margin-bound t a | no ne with + suc t I.≤? margin a
  ...   | yes pos = ⊥-elim (I.<⇒≱ (+<+ (s≤s z≤n)) (I.≤-trans pos (wrong-sign a ne)))
  ...   | no _ with + suc t I.≤? reliability | margin a I.≤? - (+ suc t)
  ...     | no _ | yes _ = s≤s z≤n
  ...     | no _ | no _ = N.≤-refl
  ...     | yes ok | no small = ⊥-elim (small (subst (λ x → x Z.≤ - (+ suc t)) (I.neg-involutive (margin a))
                                 (I.neg-mono-≤ (I.≤-trans ok (wrong-gap a ne)))))
  ...     | yes ok | yes _ with eq winner a
  ...       | no _ = N.≤-refl
  ...       | yes _ = z≤n

  hard-envelope : ℤ → ℕ
  hard-envelope g with g I.≤? 0ℤ
  ... | yes _ = 2
  ... | no _ = 0

  hard-bound : ∀ a → cost eq a (just winner) Nat.≤ hard-envelope (margin a)
  hard-bound a with eq winner a | margin a I.≤? 0ℤ
  ... | yes _ | yes _ = z≤n
  ... | yes _ | no _ = z≤n
  ... | no _ | yes _ = N.≤-refl
  ... | no ne | no pos = ⊥-elim (pos (wrong-sign a ne))
