{-# OPTIONS --safe --without-K #-}
-- Pairwise-agreement list bound for low-degree evaluation polynomials.
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (Decidable)
module Coding.PolynomialList (R : CommutativeRing 0ℓ 0ℓ)
  (_≈?_ : Decidable (CommutativeRing._≈_ R)) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; suc; _∸_; _≤_) renaming (_*_ to _*ℕ_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary.Decidable using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_; refl; cong; subst)
open import Probability.FixedWeight using (Vector; count; count-map)
open import Probability.IncidenceSelection using (points; count-mono; at-least-list-size-bound)
open import Polynomial.Dense R using (Poly; eval; addP; negP)
open import Polynomial.Roots R using (Zero; Distinct)
open import Polynomial.DenseLaws R using (toVec)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (Pointwise)
import Polynomial.Agreement R _≈?_ as P

module _ {n L d} (nodes : Fin n → Carrier) (received : Fin n → Carrier)
  (candidates : Fin (suc L) → Poly d)
  (no-zero-divisors : ∀ a b → a * b ≈ 0# → a ≈ 0# ⊎ b ≈ 0#)
  (distinct-nodes : Distinct (map nodes (points n)))
  (distinct-polynomials : ∀ i j → i ≢ j → Zero (addP (candidates i) (negP (candidates j))) → ⊥) where

  hits : Fin n → Vector (suc L)
  hits x i = does (eval (candidates i) (nodes x) ≈? received x)

  private
    yes-value : ∀ {p} {P : Set p} (d : Dec P) → does d ≡ true → P
    yes-value (yes p) _ = p
    yes-value (no _) ()

    true-value : ∀ {p} {P : Set p} (d : Dec P) → P → does d ≡ true
    true-value (yes _) _ = E.refl
    true-value (no ne) p = ⊥-elim (ne p)

    intersection : ∀ i j x → hits x i ∧ hits x j ≡ true → P.agrees (candidates i) (candidates j) (nodes x) ≡ true
    intersection i j x h with hits x i in ei | hits x j in ej
    ... | true | true = true-value (eval (candidates i) (nodes x) ≈? eval (candidates j) (nodes x)) (trans
      (yes-value (eval (candidates i) (nodes x) ≈? received x) ei)
      (sym (yes-value (eval (candidates j) (nodes x) ≈? received x) ej)))
    ... | false | _ with () ← h
    ... | true | false with () ← h

    count-agreement : ∀ (p q : Poly d) xs → P.count p q xs ≡ count (P.agrees p q) xs
    count-agreement p q [] = E.refl
    count-agreement p q (x ∷ xs) with P.agrees p q x
    ... | true = cong suc (count-agreement p q xs)
    ... | false = count-agreement p q xs

    pair-bound : ∀ i j → i ≢ j → count (λ x → hits x i ∧ hits x j) (points n) ≤ d
    pair-bound i j ne = N.≤-trans (count-mono _ _ (points n) (intersection i j))
      (subst (_≤ d) (E.trans (count-agreement (candidates i) (candidates j) (map nodes (points n)))
        (count-map (P.agrees (candidates i) (candidates j)) nodes (points n)))
        (P.agreement-bound no-zero-divisors (candidates i) (candidates j) (distinct-polynomials i j ne)
          (map nodes (points n)) distinct-nodes))

  -- A degree-≤d family gives q=d. Positivity assumptions are written as
  -- natural inequalities, so this statement does not divide by a²−nd.
  list-bound : ∀ a → d ≤ a → n *ℕ d ≤ a *ℕ a →
    (∀ i → a ≤ count (λ x → hits x i) (points n)) →
    suc L *ℕ ((a *ℕ a) ∸ (n *ℕ d)) ≤ n *ℕ (a ∸ d)
  list-bound a d≤a nd≤a² enough = at-least-list-size-bound hits a d d≤a nd≤a² enough pair-bound

-- A coefficientwise distinct family satisfies the nonzero-difference
-- hypothesis of the preceding theorem.
module DistinctCoefficients {n L d} (nodes : Fin n → Carrier) (received : Fin n → Carrier)
  (candidates : Fin (suc L) → Poly d)
  (no-zero-divisors : ∀ a b → a * b ≈ 0# → a ≈ 0# ⊎ b ≈ 0#)
  (distinct-nodes : Distinct (map nodes (points n)))
  (apart : ∀ i j → i ≢ j → Pointwise _≈_ (toVec (candidates i)) (toVec (candidates j)) → ⊥) where

  bound : ∀ a → d ≤ a → n *ℕ d ≤ a *ℕ a →
    (∀ i → a ≤ count (λ x → does (eval (candidates i) (nodes x) ≈? received x)) (points n)) →
    suc L *ℕ ((a *ℕ a) ∸ (n *ℕ d)) ≤ n *ℕ (a ∸ d)
  bound a d≤a nd≤a² enough = list-bound nodes received candidates no-zero-divisors distinct-nodes
    (λ i j ne → P.coefficient-apart-nonzero (candidates i) (candidates j) (apart i j ne)) a d≤a nd≤a² enough
