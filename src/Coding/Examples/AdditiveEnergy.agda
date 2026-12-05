{-# OPTIONS --safe --without-K #-}
-- Additive energy in ℤ/p, checked by evaluation.
--
-- E(S) = Σ_h |S ∩ (S + h)|² (`energy`). For odd prime p, classifying
-- solutions of a + b = c + d by their number of distinct entries gives
--   E(S) = 2w² − w + 4·AP3(S) + 8·Q(S),
-- AP3 = 3-element arithmetic progressions, Q = 4-element sets that split
-- into two pairs with equal sums. A cyclic interval of length m with
-- 2m − 2 < p has E = (2m³ + m)/3. Both are verified exhaustively for
-- p ≤ 13, w ≤ 6 by quest55/reference/energy_identity_check.py; here a few
-- instances are checked by evaluation. In ℤ/7, {2, 4, 5, 6} contains three
-- AP3 sets, more than the two of a 4-element integer interval.
module Coding.Examples.AdditiveEnergy where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _≡ᵇ_; _<ᵇ_)
open import Data.Nat.DivMod using (_%_)
open import Data.List.Base using (List; []; _∷_; length; upTo; any; sum; map; filterᵇ; concatMap)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- ℤ/p with p = suc p′.
module Z (p′ : ℕ) where
  p = suc p′

  member : ℕ → List ℕ → Bool
  member x = any (x ≡ᵇ_)

  C : List ℕ → ℕ → ℕ
  C S h = length (filterᵇ (λ x → member ((x + h) % p) S) S)

  energy : List ℕ → ℕ
  energy S = sum (map (λ h → C S h * C S h) (upTo p))

  -- Midpoint b with a < c, a + c = 2b, a, c ≠ b.
  ap3 : List ℕ → ℕ
  ap3 S = sum (map (λ b → sum (map (λ a → length (filterᵇ (λ c → (a <ᵇ c) ∧ ((a + c) % p ≡ᵇ (b + b) % p) ∧ not (a ≡ᵇ b) ∧ not (c ≡ᵇ b)) S)) S)) S)

  -- Sets {a, b, c, d}, a < b < c < d, with a pair-sum coincidence.
  quads : List ℕ → ℕ
  quads S = sum (map (λ a → sum (map (λ b → sum (map (λ c → length (filterᵇ (λ d →
    (a <ᵇ b) ∧ (b <ᵇ c) ∧ (c <ᵇ d) ∧ (eq a b c d ∨ eq a c b d ∨ eq a d b c)) S)) S)) S)) S)
    where
    eq : ℕ → ℕ → ℕ → ℕ → Bool
    eq a b c d = (a + b) % p ≡ᵇ (c + d) % p

  identity : List ℕ → Bool
  identity S = energy S ≡ᵇ (2 * (w * w) + 4 * ap3 S + 8 * quads S) Data.Nat.Base.∸ w
    where
    import Data.Nat.Base
    w = length S

open Z 6 renaming (energy to E₇; ap3 to AP₇; identity to id₇)
open Z 12 using () renaming (energy to E₁₃; identity to id₁₃)

-- ℤ/7, {2, 4, 5, 6}: three AP3 sets, with midpoints 4 (2, 4, 6), 5 (4, 5, 6)
-- and 2 (5, 2, 6), since 5 + 6 ≡ 2·2.
three-aps : AP₇ (2 ∷ 4 ∷ 5 ∷ 6 ∷ []) ≡ 3
three-aps = refl

checks : id₇ (2 ∷ 4 ∷ 5 ∷ 6 ∷ []) ∧ id₇ (0 ∷ 1 ∷ 3 ∷ []) ∧ id₁₃ (0 ∷ 1 ∷ 2 ∷ 5 ∷ 9 ∷ []) ∧ id₁₃ (1 ∷ 4 ∷ 6 ∷ 7 ∷ 10 ∷ 12 ∷ []) ≡ true
checks = refl

-- Intervals [0, m) in ℤ/13 (2m − 2 < 13): 3E = 2m³ + m.
intervals : map (λ m → 3 * E₁₃ (upTo m)) (1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ []) ≡ map (λ m → 2 * (m * m * m) + m) (1 ∷ 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ [])
intervals = refl
