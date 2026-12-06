{-# OPTIONS --safe --without-K #-}
-- An executable errors-and-erasures decoder by exhaustive search.
--
-- For a code with a complete list of messages, `decode S r` returns the
-- first message x with 2E(S, r, x) + |S| < d. It satisfies the
-- completeness hypothesis of `ErrorsErasures.GMD` (`complete`): whenever
-- the sent x is within the radius, the first hit is x itself, by
-- `ErrorsErasures.Unique.unique`. This is the specification-level
-- decoder; an algebraic Reed–Solomon decoder is correct when it agrees
-- with it.
open import Relation.Binary.Definitions using (DecidableEquality)
module Coding.ErrorsErasuresSearch {a} {A : Set a} (_≟_ : DecidableEquality A) where

open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Nat.Base using (ℕ; _<_; _<ᵇ_)
import Data.Nat.Properties as N
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Vec.Base using (Vec)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Coding.ErrorsErasures _≟_ using (budget; module Unique)
open import Coding.UniqueDecoding _≟_ using (module Code)

module Search {m k} {M : Set m} (encode : M → Vec A k) (d : ℕ) (far : Code.DistanceAtLeast encode d)
              (messages : List M) (listed : ∀ x → x ∈ messages) where

  first : List M → Vec Bool k → Vec A k → Maybe M
  first [] S r = nothing
  first (y ∷ ys) S r with budget S r (encode y) <ᵇ d
  ... | true = just y
  ... | false = first ys S r

  decode : Vec Bool k → Vec A k → Maybe M
  decode = first messages

  private
    found : ∀ ys S r x → x ∈ ys → budget S r (encode x) < d →
      Σ M (λ y → first ys S r ≡ just y × budget S r (encode y) < d)
    found (y ∷ ys) S r x mem lt with budget S r (encode y) <ᵇ d in e
    ... | true = y , refl , N.<ᵇ⇒< _ _ (subst T (sym e) tt)
    found (y ∷ ys) S r x (here refl) lt | false with () ← subst T e (N.<⇒<ᵇ lt)
    found (y ∷ ys) S r x (there mem) lt | false = found ys S r x mem lt

  complete : ∀ S r x → budget S r (encode x) < d → decode S r ≡ just x
  complete S r x lt with found messages S r x (listed x) lt
  ... | y , hit , lt′ = trans hit (cong just (Unique.unique encode d far S r y x lt′ lt))
