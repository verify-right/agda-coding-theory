{-# OPTIONS --safe --without-K #-}
-- Generalized binary Gilbert bound for any nonempty decidable error set.
-- Constructive counterpart of Lemma 3 of https://eprint.iacr.org/2025/648,
-- with the covering cardinal inequality 2^n ≤ |C| |E+E|.
open import Coding.Binary using (Word; _≐_; _⊞_; zero)
open import Data.Nat.Base using (ℕ)
open import Relation.Nullary.Decidable using (Dec; _×?_)
module Coding.GeneralizedGilbert {n : ℕ} (E : Word n → Set)
  (E? : ∀ a → Dec (E a)) (E-respects : ∀ {a b} → a ≐ b → E a → E b)
  (e₀ : Word n) (nonempty : E e₀) where

open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Data.Bool.Base using (_xor_; false)
import Data.Bool.Properties as B
import Data.Fin.Properties as F
open import Coding.SyndromeSearch using (exists?)
import Coding.GilbertConstruction as G
import Coding.SubspaceExtension

Difference : Word n → Set
Difference u = Σ (Word n) (λ a → E a × Σ (Word n) (λ b → E b × u ≐ (a ⊞ b)))

respects : ∀ {u v} → u ≐ v → Difference u → Difference v
respects eq (a , ea , b , eb , sum) = a , ea , b , eb , λ i → trans (sym (eq i)) (sum i)

private
  witnesses? : ∀ u a → Dec (Σ (Word n) (λ b → E b × u ≐ (a ⊞ b)))
  witnesses? u a = exists? (λ b → E b × u ≐ (a ⊞ b))
    (λ eq p → E-respects eq (Data.Product.Base.proj₁ p) ,
      λ i → trans (Data.Product.Base.proj₂ p i) (cong (a i xor_) (eq i)))
    (λ b → E? b ×? F.all? (λ i → B._≟_ (u i) (a i xor b i)))

  difference? : ∀ u → Dec (Difference u)
  difference? u = exists? (λ a → E a × Σ (Word n) (λ b → E b × u ≐ (a ⊞ b)))
    (λ eq p → E-respects eq (Data.Product.Base.proj₁ p) ,
      let b , eb , sum = Data.Product.Base.proj₂ p in
      b , eb , λ i → trans (sum i) (cong (_xor b i) (eq i)))
    (λ a → E? a ×? witnesses? u a)

  contains-zero : Difference zero
  contains-zero = e₀ , nonempty , e₀ , nonempty , λ i → sym (B.xor-same (e₀ i))

module Construction = G Difference difference? respects contains-zero
open Construction using (constructed; code-size; difference-size; size-bound; coverage) public

Code : Word n → Set
Code = Construction.Code.carrier constructed

-- Equal received words from two codeword/error pairs force equal codewords.
open import Data.Unit.Base using (⊤; tt)
import Coding.ContextualCorrection as CC
module OneContext = CC {Context = ⊤} (λ _ → E) Code

unique-correction : ∀ c d a b → Code c → Code d → E a → E b →
  (c ⊞ a) ≐ (d ⊞ b) → c ≐ d
unique-correction = OneContext.sufficient
  (Coding.SubspaceExtension.Subspace.closed (Construction.Code.space constructed))
  (λ _ → Construction.Code.avoids constructed) tt

-- Conversely, unique correction forces every forbidden difference in
-- a code containing zero to vanish. Closure is unnecessary here.
avoidance-necessary : (C : Word n → Set) → C zero →
  (∀ c d a b → C c → C d → E a → E b → (c ⊞ a) ≐ (d ⊞ b) → c ≐ d) →
  ∀ c → C c → Difference c → c ≐ zero
avoidance-necessary C cz correct = CC.necessary (λ _ → E) C cz (λ _ → correct) tt
