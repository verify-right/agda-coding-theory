{-# OPTIONS --safe --without-K #-}
module Coding.SplitCharacters where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Nat.Base using (ℕ; _+_; _≡ᵇ_)
open import Data.Integer.Base using (ℤ; 0ℤ; _*_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂)
open import Coding.Binary using (Word; dot; dot-cong)
open import Coding.Krawtchouk using (total; total-cong; ε; ε-xor; character; character-krawtchouk; krawtchouk)
open import Coding.BlockSums using (left; right; factor; split-dot)
open import Probability.FixedWeight using (weight; weight-cong; zeros)

module Split (m k : ℕ) where
  L : Word (m + k) → Word m
  L = left {m} {k}
  R : Word (m + k) → Word k
  R = right {m} {k}

  shell : ℕ → ℕ → Word (m + k) → Bool
  shell u v y = (weight (L y) ≡ᵇ u) ∧ (weight (R y) ≡ᵇ v)

  product-character : ∀ (x : Word (m + k)) u v →
    total (m + k) (λ y → if shell u v y then ε (dot x y) else 0ℤ) ≡
    krawtchouk (weight (L x)) (zeros (L x)) u * krawtchouk (weight (R x)) (zeros (R x)) v
  product-character x u v = trans (total-cong (m + k) point)
    (trans (factor m k f g f-ext g-ext)
      (cong₂ _*_ (character-krawtchouk (L x) u) (character-krawtchouk (R x) v)))
    where
    f : Word m → ℤ
    f a = if weight a ≡ᵇ u then ε (dot (L x) a) else 0ℤ
    g : Word k → ℤ
    g b = if weight b ≡ᵇ v then ε (dot (R x) b) else 0ℤ
    f-ext : ∀ {a b} → (∀ i → a i ≡ b i) → f a ≡ f b
    f-ext e = cong₂ (λ z d → if z ≡ᵇ u then ε d else 0ℤ) (weight-cong e) (dot-cong (L x) e)
    g-ext : ∀ {a b} → (∀ i → a i ≡ b i) → g a ≡ g b
    g-ext e = cong₂ (λ z d → if z ≡ᵇ v then ε d else 0ℤ) (weight-cong e) (dot-cong (R x) e)
    mask : ∀ (b c : Bool) a d → (if b ∧ c then ε (a Coding.Binary.xor d) else 0ℤ) ≡
      (if b then ε a else 0ℤ) * (if c then ε d else 0ℤ)
    mask false false a d = refl
    mask false true a d = refl
    mask true false a d = sym (ZP.*-zeroʳ (ε a))
      where open import Relation.Binary.PropositionalEquality using (sym)
    mask true true a d = ε-xor a d
    point : ∀ y → (if shell u v y then ε (dot x y) else 0ℤ) ≡ f (L y) * g (R y)
    point y = trans (cong (λ z → if shell u v y then ε z else 0ℤ) (split-dot {m} {k} x y))
      (mask (weight (L y) ≡ᵇ u) (weight (R y) ≡ᵇ v) (dot (L x) (L y)) (dot (R x) (R y)))

open import Data.Integer.Base using (+_)
open import Coding.Binary using (_⊞_)
open import Probability.FixedWeight using (vectors; count)
import Coding.MacWilliamsBinary as MW

module SplitCode (m k : ℕ) (C : Word (m + k) → Bool)
  (ext : ∀ {x y} → (∀ i → x i ≡ y i) → C x ≡ C y)
  (closed : ∀ x y → C x ≡ true → C y ≡ true → C (x ⊞ y) ≡ true) where
  module S = Split m k
  module D = MW.Code C ext closed

  identity : ∀ u v →
    + count C (vectors (m + k)) * + count (λ a → S.shell u v a ∧ D.dual a) (vectors (m + k)) ≡
    total (m + k) (λ x → if C x then
      krawtchouk (weight (S.L x)) (zeros (S.L x)) u *
      krawtchouk (weight (S.R x)) (zeros (S.R x)) v else 0ℤ)
  identity u v = trans (D.event-identity (S.shell u v))
    (total-cong (m + k) (λ x → cong (λ z → if C x then z else 0ℤ) (S.product-character x u v)))
