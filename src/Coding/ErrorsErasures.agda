{-# OPTIONS --safe --without-K #-}
-- Errors-and-erasures decoding over any alphabet with decidable equality.
--
-- An erasure pattern S marks positions to ignore. For a received word r
-- and a candidate c, E(S, r, c) counts the unerased positions where they
-- differ (`errors`). For two candidates c, c′,
--   d(c, c′) ≤ E(S, r, c) + E(S, r, c′) + |S|                  (`spread`),
-- so 2E(S, r, c) + |S| < d and 2E(S, r, c′) + |S| < d force c = c′ for a
-- code of minimum distance ≥ d (`unique`). Errors-only decoding is S = ∅.
-- Reference: Forney, "Generalized minimum distance decoding", IEEE Trans.
-- Inf. Theory 12 (1966); Cai and Zhang, arXiv:2603.20156, §II.
open import Relation.Binary.Definitions using (DecidableEquality)
module Coding.ErrorsErasures {a} {A : Set a} (_≟_ : DecidableEquality A) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; cong; sym)
open import Relation.Nullary.Decidable using (yes; no)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Coding.HammingDistance _≟_ using (miss; distance; miss-triangle)
open import Coding.UniqueDecoding _≟_ using (module Code)

-- Number of erased positions.
size : ∀ {n} → Vec Bool n → ℕ
size [] = 0
size (s ∷ S) = (if s then 1 else 0) + size S

-- Mismatches outside the erasures.
errors : ∀ {n} → Vec Bool n → Vec A n → Vec A n → ℕ
errors [] [] [] = 0
errors (s ∷ S) (x ∷ r) (y ∷ c) = (if s then 0 else miss x y) + errors S r c

private
  miss≤1 : ∀ x y → miss x y ≤ 1
  miss≤1 x y with x ≟ y
  ... | yes _ = z≤n
  ... | no _ = s≤s z≤n

  -- One coordinate.
  local : ∀ s x y z → miss y z ≤ (if s then 0 else miss x y) + (if s then 0 else miss x z) + (if s then 1 else 0)
  local true x y z = miss≤1 y z
  local false x y z = subst (miss y z ≤_) (sym (N.+-identityʳ _)) (miss-triangle y z x)

  shuffle : ∀ a b c d e f → (a + b + c) + (d + e + f) ≡ (a + d) + (b + e) + (c + f)
  shuffle = solve-∀

spread : ∀ {n} (S : Vec Bool n) (r c c′ : Vec A n) → distance c c′ ≤ errors S r c + errors S r c′ + size S
spread [] [] [] [] = z≤n
spread (s ∷ S) (x ∷ r) (y ∷ c) (z ∷ c′) =
  subst (miss y z + distance c c′ ≤_) (shuffle (if s then 0 else miss x y) (if s then 0 else miss x z) (if s then 1 else 0) (errors S r c) (errors S r c′) (size S))
    (N.+-mono-≤ (local s x y z) (spread S r c c′))

-- Two candidates both within the errors-and-erasures radius coincide.
module Unique {m k} {M : Set m} (encode : M → Vec A k) where
  open Code encode using (DistanceAtLeast)

  unique : ∀ d → DistanceAtLeast d → ∀ (S : Vec Bool k) r x y →
    errors S r (encode x) + errors S r (encode x) + size S < d →
    errors S r (encode y) + errors S r (encode y) + size S < d → x ≡ y
  unique d far S r x y bx by = far x y (N.≤-<-trans (spread S r (encode x) (encode y)) half)
    where
    -- E₁ + E₂ + s < d from 2E₁ + s < d and 2E₂ + s < d.
    half : errors S r (encode x) + errors S r (encode y) + size S < d
    half = average (errors S r (encode x)) (errors S r (encode y)) (size S) d bx by
      where
      average : ∀ a b s d → a + a + s < d → b + b + s < d → a + b + s < d
      average a b s d p q with N.≤-total a b
      ... | inj₁ a≤b = N.≤-<-trans (N.+-monoˡ-≤ s (N.+-monoˡ-≤ b a≤b)) q
      ... | inj₂ b≤a = N.≤-<-trans (N.+-monoˡ-≤ s (N.+-monoʳ-≤ a b≤a)) p
