{-# OPTIONS --safe --without-K #-}
-- Double counting the parity character over a predicate and a weight shell.
module Coding.CharacterShell where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Integer.Base using (ℤ; 0ℤ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Coding.Binary using (Word; dot; dot-comm)
open import Coding.Krawtchouk using (total; total-cong; character; character-krawtchouk; krawtchouk; ε)
open import Coding.CosetEnumerator using (total-swap; total-if)
open import Coding.SubspaceCharacters using (signed)
open import Probability.FixedWeight using (weight; zeros)

-- Sum the code character over a shell, or sum shell characters over the code.
shell-transform : ∀ {n} (C : Word n → Bool) (w : ℕ) →
  total n (λ a → if weight a ≡ᵇ w then signed C a else 0ℤ) ≡
  total n (λ x → if C x then krawtchouk (weight x) (zeros x) w else 0ℤ)
shell-transform {n} C w =
  trans (total-cong n (λ a → sym (total-if n (weight a ≡ᵇ w) _)))
  (trans (total-swap n n _)
  (total-cong n (λ x → trans (total-cong n (λ a → exchange (weight a ≡ᵇ w) (C x) (dot-comm a x)))
    (trans (total-if n (C x) _) (cong (λ z → if C x then z else 0ℤ) (character-krawtchouk x w))))))
  where
  exchange : ∀ {p q} (b c : Bool) → p ≡ q →
    (if b then (if c then ε p else 0ℤ) else 0ℤ) ≡
    (if c then (if b then ε q else 0ℤ) else 0ℤ)
  exchange false false e = refl
  exchange false true e = refl
  exchange true false e = refl
  exchange true true e = cong ε e
