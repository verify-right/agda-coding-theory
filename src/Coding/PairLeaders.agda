{-# OPTIONS --safe --without-K #-}
-- Syndromes of words with at most two ones.
--
-- Let H have the given columns. By linearity H(e_a) is column a, and
-- H(e_a + e_b) is the sum of columns a and b (`apply-word`). So a table of
-- such leaders is certified by adding columns (`certificate`), without
-- evaluating a matrix product (`valid`).
module Coding.PairLeaders where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; _xor_; not; T)
open import Data.Bool.Properties using (T-∧)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (ℕ; _≤_; z≤n; s≤s)
import Data.Nat.Base as ℕ
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; lookup; replicate; zipWith)
open import Data.Vec.Properties using (lookup-replicate; lookup-zipWith)
open import Function.Bundles using (Equivalence)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Coding.Binary using (Word; Matrix; apply; delta; dot; dot-cong; dot-unit; dot-add; _⊞_; _≐_)
open import Coding.Covering using (Covering; check; certified; complete; everywhere; everywhere-sound; same; same-sound)
open import Probability.FixedWeight using (weight)

-- Words with at most two ones, given by their positions.
data Leader (n : ℕ) : Set where
  none : Leader n
  one : Fin n → Leader n
  two : Fin n → Fin n → Leader n

word : ∀ {n} → Leader n → Word n
word none j = false
word (one a) j = does (j ≟ a)
word (two a b) j = does (j ≟ a) ∨ does (j ≟ b)

size : ∀ {n} → Leader n → ℕ
size none = 0
size (one _) = 1
size (two _ _) = 2

distinct : ∀ {n} → Leader n → Bool
distinct (two a b) = not (does (a ≟ b))
distinct _ = true

private
  weight-zero : ∀ n → weight {n} (λ _ → false) ≡ 0
  weight-zero ℕ.zero = refl
  weight-zero (ℕ.suc n) = weight-zero n

  weight-one : ∀ {n} (a : Fin n) → weight (word (one a)) ≡ 1
  weight-one {ℕ.suc n} zero = cong ℕ.suc (weight-zero n)
  weight-one (suc a) = weight-one a

  unit : ∀ {n} (a j : Fin n) → does (j ≟ a) ≡ delta a j
  unit zero zero = refl
  unit zero (suc j) = refl
  unit (suc a) zero = refl
  unit (suc a) (suc j) = unit a j

  -- Distinct positions never both hold, so "or" is addition.
  or-xor : ∀ {n} (a b j : Fin n) → T (not (does (a ≟ b))) →
    does (j ≟ a) ∨ does (j ≟ b) ≡ does (j ≟ a) xor does (j ≟ b)
  or-xor zero (suc b) zero t = refl
  or-xor zero (suc b) (suc j) t = refl
  or-xor (suc a) zero zero t = refl
  or-xor (suc a) zero (suc j) t with does (j ≟ a)
  ... | true = refl
  ... | false = refl
  or-xor (suc a) (suc b) zero t = refl
  or-xor (suc a) (suc b) (suc j) t = or-xor a b j t

  weight-or-false : ∀ {n} (a : Fin n) → weight (λ j → does (j ≟ a) ∨ false) ≡ 1
  weight-or-false {ℕ.suc n} zero = cong ℕ.suc (weight-zero n)
  weight-or-false (suc a) = weight-or-false a

weight-word : ∀ {n} (l : Leader n) → T (distinct l) → weight (word l) ≡ size l
weight-word {n} none t = weight-zero n
weight-word (one a) t = weight-one a
weight-word (two zero (suc b)) t = cong ℕ.suc (weight-one b)
weight-word (two (suc a) zero) t = cong ℕ.suc (weight-or-false a)
weight-word (two (suc a) (suc b)) t = weight-word (two a b) t

size≤2 : ∀ {n} (l : Leader n) → size l ≤ 2
size≤2 none = z≤n
size≤2 (one _) = s≤s z≤n
size≤2 (two _ _) = s≤s (s≤s z≤n)

module _ {m n} (columns : Vec (Vec Bool m) n) where

  matrix : Matrix m n
  matrix r c = lookup (lookup columns c) r

  syndrome : Leader n → Vec Bool m
  syndrome none = replicate m false
  syndrome (one a) = lookup columns a
  syndrome (two a b) = zipWith _xor_ (lookup columns a) (lookup columns b)

  private
    dot-false : ∀ {k} (w : Word k) → dot w (λ _ → false) ≡ false
    dot-false {ℕ.zero} w = refl
    dot-false {ℕ.suc k} w with w zero
    ... | true = dot-false (λ i → w (suc i))
    ... | false = dot-false (λ i → w (suc i))

    column : ∀ a r → apply matrix (word (one a)) r ≡ matrix r a
    column a r = trans (dot-cong (matrix r) (unit a)) (dot-unit (matrix r) a)

  apply-word : ∀ l → T (distinct l) → apply matrix (word l) ≐ lookup (syndrome l)
  apply-word none t r = trans (dot-false (matrix r)) (sym (lookup-replicate r false))
  apply-word (one a) t r = column a r
  apply-word (two a b) t r =
    trans (dot-cong (matrix r) (λ j → or-xor a b j t))
      (trans (dot-add (matrix r) (word (one a)) (word (one b)))
        (trans (cong₂ _xor_ (column a r) (column b r))
          (sym (lookup-zipWith _xor_ r (lookup columns a) (lookup columns b)))))

  -- Every entry has distinct positions and the right column sum.
  certificate : (Vec Bool m → Leader n) → Bool
  certificate table = everywhere m λ s →
    distinct (table s) ∧ same (lookup (syndrome (table s))) (lookup s)

  module Certified (table : Vec Bool m → Leader n) (ok : T (certificate table)) where

    private
      entry : ∀ s → T (distinct (table s)) × T (same (lookup (syndrome (table s))) (lookup s))
      entry s = Equivalence.to T-∧ (everywhere-sound m _ ok s)

    weight-table : ∀ s → weight (word (table s)) ≡ size (table s)
    weight-table s = weight-word (table s) (proj₁ (entry s))

    -- H is an argument, so that a client's name for the matrix is compared
    -- with `matrix` only, and `check` is not evaluated.
    valid : ∀ {H} → H ≡ matrix → check H 2 (λ s → word (table s)) ≡ true
    valid refl = complete matrix 2 (λ s → word (table s))
      (λ s r → trans (apply-word (table s) (proj₁ (entry s)) r) (same-sound _ _ (proj₂ (entry s)) r))
      (λ s → subst (_≤ 2) (sym (weight-table s)) (size≤2 (table s)))

    covering : ∀ {H} → H ≡ matrix → Covering H 2
    covering {H} e = certified H 2 (λ s → word (table s)) (subst T (sym (valid e)) _)
