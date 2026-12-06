{-# OPTIONS --safe --without-K #-}
-- Constructive binary MacWilliams identity, with unnormalized integer counts.
module Coding.MacWilliamsBinary where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
import Data.Bool.Properties as B
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Integer.Base using (ℤ; +_; 0ℤ; 1ℤ; _*_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no; _×?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Coding.Binary using (Word; dot; dot-cong; _⊞_)
open import Coding.Krawtchouk using (total; total-cong; total-scale; krawtchouk; ε)
open import Coding.CosetEnumerator using (indicator-total)
open import Coding.SubspaceCharacters using (signed; orthogonal; nonorthogonal-code)
open import Coding.CharacterShell using (event-transform)
open import Coding.SyndromeSearch using (exists?)
open import Probability.FixedWeight using (weight; zeros; vectors; count)

module Code {n : ℕ} (C : Word n → Bool)
  (ext : ∀ {x y} → (∀ i → x i ≡ y i) → C x ≡ C y)
  (closed : ∀ x y → C x ≡ true → C y ≡ true → C (x ⊞ y) ≡ true) where

  odd? : ∀ a → Dec (Data.Product.Base.Σ (Word n) (λ x → C x ≡ true × dot a x ≡ true))
  odd? a = exists? (λ x → C x ≡ true × dot a x ≡ true)
    (λ p (cx , ax) → trans (sym (ext p)) cx , trans (sym (dot-cong a p)) ax)
    (λ x → (C x B.≟ true) ×? (dot a x B.≟ true))

  dual : Word n → Bool
  dual a with odd? a
  ... | yes _ = false
  ... | no _ = true

  value : ∀ a → signed C a ≡ (if dual a then + count C (vectors n) else 0ℤ)
  value a with odd? a
  ... | yes (x , cx , ax) = nonorthogonal-code C a x ext closed cx ax
  ... | no absent = orthogonal C a (λ x cx → even x cx (dot a x) refl)
    where
    even : ∀ x → C x ≡ true → ∀ b → dot a x ≡ b → dot a x ≡ false
    even x cx false eq = eq
    even x cx true eq = ⊥-elim (absent (x , cx , eq))

  event-identity : ∀ E →
    + count C (vectors n) * + count (λ a → E a ∧ dual a) (vectors n) ≡
    total n (λ x → if C x then total n (λ a → if E a then ε (dot x a) else 0ℤ) else 0ℤ)
  event-identity E = trans (sym left) (event-transform C E)
    where
    c = + count C (vectors n)
    mask : ∀ (b d : Bool) → (if b then (if d then c else 0ℤ) else 0ℤ) ≡ c * (if b ∧ d then 1ℤ else 0ℤ)
    mask false d = sym (ZP.*-zeroʳ c)
    mask true false = sym (ZP.*-zeroʳ c)
    mask true true = sym (ZP.*-identityʳ c)
    left : total n (λ a → if E a then signed C a else 0ℤ) ≡
      c * + count (λ a → E a ∧ dual a) (vectors n)
    left = trans (total-cong n (λ a → trans (cong (λ z → if E a then z else 0ℤ) (value a)) (mask (E a) (dual a))))
      (trans (total-scale n c _) (cong (c *_) (indicator-total {n} (λ a → E a ∧ dual a))))

  identity : ∀ w →
    + count C (vectors n) * + count (λ a → (weight a ≡ᵇ w) ∧ dual a) (vectors n) ≡
    total n (λ x → if C x then krawtchouk (weight x) (zeros x) w else 0ℤ)
  identity w = trans (event-identity (λ a → weight a ≡ᵇ w))
    (total-cong n (λ x → cong (λ z → if C x then z else 0ℤ) (Coding.Krawtchouk.character-krawtchouk x w)))
