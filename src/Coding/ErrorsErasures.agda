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
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; cong; sym; trans)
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

------------------------------------------------------------------------
-- Weighted (Forney) distance with rational reliabilities ρⱼ = pⱼ/Q,
-- pⱼ ≤ Q. Scaled by Q, position j costs Q − pⱼ if rⱼ = cⱼ and Q + pⱼ
-- otherwise (`cost`); W = Σⱼ cost (`weighted`). Where c and c′ differ, at
-- most one agrees with r, so their costs sum to ≥ 2Q:
--   W(c) + W(c′) ≥ 2Q·d(c, c′)                                  (`pair`).
-- Hence W(c) < Q·d and W(c′) < Q·d force c = c′ (`Weighted.unique`).

open import Data.Nat.Base using (_*_; _∸_)

cost : ℕ → ℕ → A → A → ℕ
cost Q p x y with x ≟ y
... | yes _ = Q ∸ p
... | no _ = Q + p

weighted : ∀ {n} → ℕ → Vec ℕ n → Vec A n → Vec A n → ℕ
weighted Q [] [] [] = 0
weighted Q (p ∷ ps) (x ∷ r) (y ∷ c) = cost Q p x y + weighted Q ps r c

private
  two : ∀ Q p → p ≤ Q → Q + Q ≡ (Q ∸ p) + (Q + p)
  two Q p p≤Q = trans
    (cong (_+ Q) (sym (N.m∸n+n≡m p≤Q)))
    (trans (N.+-assoc (Q ∸ p) p Q) (cong ((Q ∸ p) +_) (N.+-comm p Q)))

  -- One coordinate: 2Q·[y ≠ z] ≤ cost(y) + cost(z).
  pair-local : ∀ Q p x y z → p ≤ Q → (Q + Q) * miss y z ≤ cost Q p x y + cost Q p x z
  pair-local Q p x y z p≤Q with y ≟ z | x ≟ y | x ≟ z
  ... | yes _ | _ | _ = N.≤-trans (N.≤-reflexive (N.*-zeroʳ (Q + Q))) z≤n
  ... | no ne | yes xy | yes xz with () ← ne (trans (sym xy) xz)
  ... | no _ | yes _ | no _ = subst (_≤ (Q ∸ p) + (Q + p)) (sym (N.*-identityʳ (Q + Q)))
          (N.≤-reflexive (two Q p p≤Q))
  ... | no _ | no _ | yes _ = subst (_≤ (Q + p) + (Q ∸ p)) (sym (N.*-identityʳ (Q + Q)))
          (N.≤-reflexive (trans (two Q p p≤Q) (N.+-comm (Q ∸ p) (Q + p))))
  ... | no _ | no _ | no _ = subst (_≤ (Q + p) + (Q + p)) (sym (N.*-identityʳ (Q + Q)))
          (N.+-mono-≤ (N.m≤m+n Q p) (N.m≤m+n Q p))

  shuffle₂ : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  shuffle₂ = solve-∀

-- Reliabilities bounded by Q.
data Bounded (Q : ℕ) : ∀ {n} → Vec ℕ n → Set where
  [] : Bounded Q []
  _∷_ : ∀ {n p} {ps : Vec ℕ n} → p ≤ Q → Bounded Q ps → Bounded Q (p ∷ ps)

pair : ∀ {n} Q (ps : Vec ℕ n) → Bounded Q ps → ∀ (r c c′ : Vec A n) →
  (Q + Q) * distance c c′ ≤ weighted Q ps r c + weighted Q ps r c′
pair Q [] [] [] [] [] = subst (_≤ 0) (sym (N.*-zeroʳ (Q + Q))) z≤n
pair Q (p ∷ ps) (b ∷ bs) (x ∷ r) (y ∷ c) (z ∷ c′) =
  N.≤-trans (N.≤-reflexive (N.*-distribˡ-+ (Q + Q) (miss y z) (distance c c′)))
    (subst ((Q + Q) * miss y z + (Q + Q) * distance c c′ ≤_)
      (shuffle₂ (cost Q p x y) (cost Q p x z) (weighted Q ps r c) (weighted Q ps r c′))
      (N.+-mono-≤ (pair-local Q p x y z b) (pair Q ps bs r c c′)))

module Weighted {m k} {M : Set m} (encode : M → Vec A k) where
  open Code encode using (DistanceAtLeast)

  unique : ∀ d → DistanceAtLeast d → ∀ Q (ps : Vec ℕ k) → Bounded Q ps → ∀ r x y →
    weighted Q ps r (encode x) < Q * d → weighted Q ps r (encode y) < Q * d → x ≡ y
  unique d far Q ps b r x y wx wy = far x y (N.*-cancelˡ-< (Q + Q) _ d (N.≤-<-trans (pair Q ps b r (encode x) (encode y))
    (N.<-≤-trans (N.+-mono-< wx wy) (N.≤-reflexive (sym (N.*-distribʳ-+ d Q Q))))))
