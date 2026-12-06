{-# OPTIONS --safe --without-K #-}
-- A multistage decoder updates its residual using the symbol it decided.
-- The ideal comparison instead subtracts the transmitted symbol at each
-- stage. Both traces agree up to the first incorrect decision.
module Coding.IdealStages where

open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; sym; trans)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Nullary.Decidable using (yes; no)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe.Properties using (just-injective)

module Trace {State Symbol : Set} (_≟_ : DecidableEquality Symbol) where
  record Stage : Set where
    field
      sent : Symbol
      decide : State → Maybe Symbol
      subtract : State → Symbol → State
  open Stage

  intended : List Stage → List Symbol
  intended [] = []
  intended (s ∷ ss) = sent s ∷ intended ss

  decode : List Stage → State → Maybe (List Symbol)
  decode [] z = just []
  decode (s ∷ ss) z with decide s z
  ... | nothing = nothing
  ... | just a = Data.Maybe.Base.map (a ∷_) (decode ss (subtract s z a))

  data FirstFault : List Stage → State → Set where
    here : ∀ {s ss z} → decide s z ≢ just (sent s) → FirstFault (s ∷ ss) z
    later : ∀ {s ss z} → decide s z ≡ just (sent s) →
      FirstFault ss (subtract s z (sent s)) → FirstFault (s ∷ ss) z

  first-failure : ∀ ss z → decode ss z ≢ just (intended ss) → FirstFault ss z
  first-failure [] z failed = ⊥-elim (failed refl)
  first-failure (s ∷ ss) z failed with decide s z in h
  ... | nothing = here (λ eq → disjoint h eq)
    where
    disjoint : ∀ {A : Set} {x : Maybe A} {a} → x ≡ nothing → x ≡ just a → ⊥
    disjoint refl ()
  ... | just a with a ≟ sent s
  ...   | no ne = here (λ eq → ne (just-injective (trans (sym h) eq)))
  ...   | yes refl = later h (first-failure ss (subtract s z a) (λ eq → failed (cong (Data.Maybe.Base.map (a ∷_)) eq)))
