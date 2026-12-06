{-# OPTIONS --safe --without-K #-}
-- Character orthogonality for a binary set closed under translation.
-- Related: Forney, "Codes on Graphs: Normal Realizations," §3;
-- https://arxiv.org/abs/0911.5508.
module Coding.SubspaceCharacters where

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true; false; _xor_; if_then_else_)
import Data.Bool.Properties as B
open import Data.Integer.Base as Z using (ℤ; +_; 0ℤ; -1ℤ; _+_; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Coding.Binary using (Word; dot; dot-add; dot-cong; _⊞_)
open import Coding.Krawtchouk using (total; total-cong; total-scale; ε; ε-xor; scale-if)
open import Coding.Systematic using (translate; Respects)
open import Coding.CosetEnumerator using (indicator-total)
open import Probability.FixedWeight using (vectors; count)

-- A finite sum over all codewords, without requiring an enumeration of C.
signed : ∀ {n} → (Word n → Bool) → Word n → ℤ
signed {n} C a = total n (λ x → if C x then ε (dot a x) else 0ℤ)

-- Translation by a member with odd pairing flips the character sign. The
-- supplied translation law is implied by closure of a binary linear code.
nonorthogonal : ∀ {n} (C : Word n → Bool) (a t : Word n) →
  (∀ {x y} → (∀ i → x i ≡ y i) → C x ≡ C y) →
  (∀ x → C (x ⊞ t) ≡ C x) → dot a t ≡ true → signed C a ≡ 0ℤ
nonorthogonal {n} C a t ext stable odd = zero-result
  where
  f : Word n → ℤ
  f x = if C x then ε (dot a x) else 0ℤ
  respects : Respects f
  respects eq = cong₂ (λ b z → if b then ε z else 0ℤ) (ext eq) (dot-cong a eq)
  flip : ∀ x → f (x ⊞ t) ≡ -1ℤ * f x
  flip x = trans (cong₂ (λ b z → if b then ε z else 0ℤ) (stable x) (trans (dot-add a x t) (cong (dot a x Coding.Binary.xor_) odd)))
    (trans (cong (λ z → if C x then z else 0ℤ) (ε-xor (dot a x) true))
      (trans (cong (λ z → if C x then z else 0ℤ) (ZP.*-comm (ε (dot a x)) -1ℤ)) (scale-if -1ℤ (C x) (ε (dot a x)))))
    where import Coding.Binary
  s = signed C a
  negated : s ≡ -1ℤ * s
  negated = trans (sym (translate n f respects t)) (trans (total-cong n flip) (total-scale n -1ℤ f))
  doubled : (+ 2) * s ≡ 0ℤ
  doubled = trans (rearrange s) (trans (cong (λ z → s + z) negated) (cancel s))
    where
    rearrange : ∀ z → (+ 2) * z ≡ z + z
    rearrange = solve-∀
    cancel : ∀ z → z + -1ℤ * z ≡ 0ℤ
    cancel = solve-∀
  zero-result : s ≡ 0ℤ
  zero-result with ZP.i*j≡0⇒i≡0∨j≡0 (+ 2) doubled
  ... | inj₁ ()
  ... | inj₂ z = z

-- A character that is trivial on the set sums to its cardinality.
orthogonal : ∀ {n} (C : Word n → Bool) (a : Word n) →
  (∀ x → C x ≡ true → dot a x ≡ false) → signed C a ≡ + count C (vectors n)
orthogonal {n} C a all-even = trans (total-cong n term) (indicator-total C)
  where
  term : ∀ x → (if C x then ε (dot a x) else 0ℤ) ≡ (if C x then Z.1ℤ else 0ℤ)
  term x with C x in eq
  ... | false = refl
  ... | true = cong ε (all-even x eq)

private
  xor-cancel : ∀ a b → (a xor b) xor b ≡ a
  xor-cancel a b = trans (B.xor-assoc a b b) (trans (cong (a xor_) (B.xor-same b)) (B.xor-identityʳ a))
  false≠true : false ≡ true → ⊥
  false≠true ()

-- Closure under XOR and membership of t provide the translation law.
closed-translation : ∀ {n} (C : Word n → Bool) (t : Word n) →
  (∀ {x y} → (∀ i → x i ≡ y i) → C x ≡ C y) →
  (∀ x y → C x ≡ true → C y ≡ true → C (x ⊞ y) ≡ true) → C t ≡ true →
  ∀ x → C (x ⊞ t) ≡ C x
closed-translation C t ext closed member x with C x in cx | C (x ⊞ t) in ct
... | true | true = refl
... | true | false = ⊥-elim (false≠true (trans (sym ct) (closed x t cx member)))
... | false | false = refl
... | false | true = ⊥-elim (false≠true (trans (sym cx)
  (trans (sym (ext (λ i → xor-cancel (x i) (t i)))) (closed (x ⊞ t) t ct member))))

-- The nontrivial-character case for any finite XOR-closed code predicate.
nonorthogonal-code : ∀ {n} (C : Word n → Bool) (a t : Word n) →
  (∀ {x y} → (∀ i → x i ≡ y i) → C x ≡ C y) →
  (∀ x y → C x ≡ true → C y ≡ true → C (x ⊞ y) ≡ true) →
  C t ≡ true → dot a t ≡ true → signed C a ≡ 0ℤ
nonorthogonal-code C a t ext closed member = nonorthogonal C a t ext (closed-translation C t ext closed member)
