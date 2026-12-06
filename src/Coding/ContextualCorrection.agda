{-# OPTIONS --safe --without-K #-}
-- Unique correction when the decoder knows which error family applies.
-- Constructive counterpart of Lemma 5 of https://eprint.iacr.org/2025/648.
open import Coding.Binary using (Word; _≐_; _⊞_; zero)
open import Data.Nat.Base using (ℕ)
module Coding.ContextualCorrection {n : ℕ} {Context : Set}
  (E : Context → Word n → Set) (C : Word n → Set) where

open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Bool.Base using (_xor_)
import Data.Bool.Properties as B
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)
import Algebra.Properties.CommutativeSemigroup Coding.Binary.Law.+-commutativeSemigroup as M

Difference : Context → Word n → Set
Difference k u = Σ (Word n) (λ a → E k a × Σ (Word n) (λ b → E k b × u ≐ (a ⊞ b)))

-- If no nonzero codeword belongs to a same-context difference set,
-- received words identify the codeword once the context is known.
sufficient :
  (∀ {c d} → C c → C d → C (c ⊞ d)) →
  (∀ k u → C u → Difference k u → u ≐ zero) →
  ∀ k c d a b → C c → C d → E k a → E k b → (c ⊞ a) ≐ (d ⊞ b) → c ≐ d
sufficient closed avoids k c d a b cc cd ea eb received i = Coding.Binary.xor-zero (c i) (d i) (safe i)
  where
  same : (c ⊞ d) ≐ (a ⊞ b)
  same j = Coding.Binary.xor-zero (c j xor d j) (a j xor b j)
    (trans (M.medial (c j) (d j) (a j) (b j))
      (trans (cong (_xor (d j xor b j)) (received j)) (B.xor-same (d j xor b j))))
  safe : (c ⊞ d) ≐ zero
  safe = avoids k _ (closed cc cd) (a , ea , b , eb , same)

-- Conversely, zero membership and correction imply the avoidance condition.
necessary : C zero →
  (∀ k c d a b → C c → C d → E k a → E k b → (c ⊞ a) ≐ (d ⊞ b) → c ≐ d) →
  ∀ k c → C c → Difference k c → c ≐ zero
necessary cz correct k c cc (a , ea , b , eb , sum) = correct k c zero a b cc cz ea eb received
  where
  received : (c ⊞ a) ≐ (zero ⊞ b)
  received i = trans (cong (_xor a i) (sum i))
    (trans (B.xor-comm (a i xor b i) (a i))
      (trans (sym (B.xor-assoc (a i) (a i) (b i))) (cong (_xor b i) (B.xor-same (a i)))))
