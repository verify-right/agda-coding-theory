{-# OPTIONS --safe --without-K #-}
-- Syndrome decoding for binary linear codes. Equality of words is pointwise;
-- no function extensionality or assumption about how leaders are chosen is
-- needed. A leader must respect pointwise equality of syndromes.
module Coding.SyndromeLeader where

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; false; true; _xor_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
open import Coding.Binary using (Word; Matrix; _≐_; _⊞_; apply; Kernel; syndrome-coset)

module Decoder {m n : ℕ} (H : Matrix m n) (leader : Word m → Word n)
  (leader-cong : ∀ {s t} → s ≐ t → leader s ≐ leader t) where

  decode : Word n → Word n
  decode y = y ⊞ leader (apply H y)

  private
    swap : ∀ a b c → (a xor b) xor c ≡ (a xor c) xor b
    swap false false false = refl
    swap false false true = refl
    swap false true false = refl
    swap false true true = refl
    swap true false false = refl
    swap true false true = refl
    swap true true false = refl
    swap true true true = refl

    cancel : ∀ a b → (a xor b ≡ b) → a ≡ false
    cancel false false _ = refl
    cancel false true _ = refl

    restore : ∀ a b → a ≡ false → a xor b ≡ b
    restore false false _ = refl
    restore false true _ = refl

  equivariant : ∀ y c → Kernel H c → decode (y ⊞ c) ≐ (decode y ⊞ c)
  equivariant y c hc i = trans
    (cong ((y i xor c i) xor_) (leader-cong (syndrome-coset H y c hc) i))
    (swap (y i) (c i) (leader (apply H y) i))

  success→zero : ∀ e c → Kernel H c → decode (e ⊞ c) ≐ c → decode e ≐ (λ _ → false)
  success→zero e c hc success i = cancel (decode e i) (c i)
    (trans (sym (equivariant e c hc i)) (success i))

  zero→success : ∀ e c → Kernel H c → decode e ≐ (λ _ → false) → decode (e ⊞ c) ≐ c
  zero→success e c hc success i = trans (equivariant e c hc i) (restore (decode e i) (c i) (success i))

module Example where
  open import Data.Fin.Base as Fin using (Fin; zero; suc)
  open import Coding.Binary using (zero)

  -- The parity check for the repetition code {00, 11}.
  H : Matrix 1 2
  H _ _ = true

  leader : Word 1 → Word 2
  leader s Fin.zero = s Fin.zero
  leader s (Fin.suc Fin.zero) = false

  leader-cong : ∀ {s t} → s ≐ t → leader s ≐ leader t
  leader-cong eq Fin.zero = eq Fin.zero
  leader-cong eq (Fin.suc Fin.zero) = refl

  module D = Decoder H leader leader-cong

  error codeword : Word 2
  error Fin.zero = true
  error (Fin.suc Fin.zero) = false
  codeword _ = true

  correction : D.decode (error ⊞ codeword) ≐ codeword
  correction Fin.zero = refl
  correction (Fin.suc Fin.zero) = refl
