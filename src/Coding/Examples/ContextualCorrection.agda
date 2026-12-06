{-# OPTIONS --safe --without-K #-}
module Coding.Examples.ContextualCorrection where

open import Data.Bool.Base using (Bool; true; false; _xor_)
import Data.Bool.Properties as B
open import Data.Fin.Base using (zero)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (_,_ )
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong₂)
open import Coding.Binary using (Word; _≐_; _⊞_)
import Coding.Binary as Binary
import Coding.ContextualCorrection as CC

-- The context tells the decoder which single error bit was applied.
E : Bool → Word 1 → Set
E k a = ∀ i → a i ≡ k
C : Word 1 → Set
C _ = ⊤
module X = CC E C

avoids : ∀ k u → C u → X.Difference k u → u ≐ Binary.zero
avoids k u _ (a , ea , b , eb , eq) i =
  trans (eq i) (trans (cong₂ _xor_ (ea i) (eb i)) (B.xor-same k))

correct = X.sufficient (λ _ _ → tt) avoids

-- Without the context, zero plus zero and one plus one coincide.
one : Word 1
one _ = true
zero-word : Word 1
zero-word _ = false
collision : (zero-word ⊞ zero-word) ≐ (one ⊞ one)
collision _ = refl
not-equal : one ≐ zero-word → ⊥
not-equal e with e zero
... | ()
