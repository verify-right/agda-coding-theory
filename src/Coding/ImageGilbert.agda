{-# OPTIONS --safe --without-K #-}
-- Gilbert construction for a Boolean set of finite binary vectors.
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true)
open import Data.Vec.Base using (Vec; tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Coding.Binary using (zero)
module Coding.ImageGilbert {n : ℕ} (p : Vec Bool n → Bool) (zero-in : p (tabulate zero) ≡ true) where

open import Data.Nat.Base using (_≤_; _^_)
open import Data.Bool.Base using (false; if_then_else_)
import Data.Bool.Properties as B
open import Data.Vec.Base using (lookup)
import Data.Vec.Properties as VP
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable using (Dec; does)
open import Coding.Binary using (Word; _≐_)
open import Probability.Finite using (Finite; bool; vectors≡)
open import Probability.FixedWeight using (count; count-total)
import Coding.GilbertConstruction as G

D : Word n → Set
D x = p (tabulate x) ≡ true
D? : ∀ x → Dec (D x)
D? x = B._≟_ (p (tabulate x)) true
respects : ∀ {a b} → a ≐ b → D a → D b
respects eq = subst (λ v → p v ≡ true) (VP.tabulate-cong eq)

module Construction = G D D? respects zero-in
open Construction using (constructed; code-size; difference-size; size-bound) public

private
  decision-bit : ∀ b → does (B._≟_ b true) ≡ b
  decision-bit true = refl
  decision-bit false = refl

-- The forbidden-set count agrees with the supplied vector predicate.
difference-count : difference-size ≡ count p (Finite.elements (vectors≡ bool n))
difference-count = trans (Finite.sum-cong (vectors≡ bool n) (λ v → cong (λ z → if z then 1 else 0)
  (trans (decision-bit (p (tabulate (lookup v)))) (cong p (VP.tabulate∘lookup v)))))
  (sym (count-total p (Finite.elements (vectors≡ bool n))))
