{-# OPTIONS --safe --without-K #-}
-- Pairwise-agreement list bound for arbitrary finite-alphabet words.
-- Related: Haböck, https://eprint.iacr.org/2022/1216, Appendix A.
open import Relation.Binary.Definitions using (DecidableEquality)
module Coding.AgreementList {ℓ} {A : Set ℓ} (_≟_ : DecidableEquality A) where

open import Data.Nat.Base using (ℕ; suc; _*_; _∸_; _≤_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; [])
open import Relation.Nullary.Decidable using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans)
open import Data.Empty using (⊥-elim)
open import Probability.FixedWeight using (Vector; count)
open import Probability.IncidenceSelection using (points; count-mono; at-least-list-size-bound)

module _ {n L} (received : Fin n → A) (candidates : Fin (suc L) → Fin n → A) where
  hits : Fin n → Vector (suc L)
  hits x i = does (candidates i x ≟ received x)

  agreement : Fin (suc L) → Fin (suc L) → Fin n → Bool
  agreement i j x = does (candidates i x ≟ candidates j x)

  private
    yes-value : ∀ {p} {P : Set p} (d : Dec P) → does d ≡ true → P
    yes-value (yes p) _ = p
    yes-value (no _) ()

    true-value : ∀ {p} {P : Set p} (d : Dec P) → P → does d ≡ true
    true-value (yes _) _ = refl
    true-value (no ne) p = ⊥-elim (ne p)

    intersection : ∀ i j x → hits x i ∧ hits x j ≡ true → agreement i j x ≡ true
    intersection i j x h with hits x i in ei | hits x j in ej
    ... | true | true = true-value (candidates i x ≟ candidates j x) (trans (yes-value (candidates i x ≟ received x) ei) (sym (yes-value (candidates j x ≟ received x) ej)))
    ... | false | _ with () ← h
    ... | true | false with () ← h

  -- A family with a agreements to the received word and at most q mutual
  -- agreements has the usual division-free list-size bound.
  list-bound : ∀ a q → q ≤ a → n * q ≤ a * a →
    (∀ i → a ≤ count (λ x → hits x i) (points n)) →
    (∀ i j → i ≢ j → count (agreement i j) (points n) ≤ q) →
    suc L * ((a * a) ∸ (n * q)) ≤ n * (a ∸ q)
  list-bound a q q≤a nq≤a² enough pair-limit =
    at-least-list-size-bound hits a q q≤a nq≤a² enough
      (λ i j ne → N.≤-trans (count-mono _ _ (points n) (intersection i j)) (pair-limit i j ne))
