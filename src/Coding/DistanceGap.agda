{-# OPTIONS --safe --without-K #-}
-- Distance-gap decoding (HARE, ePrint 2026/544, §3).
--
-- Accept codeword c for received r when every other codeword is more than
-- α farther from r: d(r, c) + α < d(r, c′) for all c′ ≠ c (`Accepts`).
-- For a code of minimum distance ≥ d and an error of weight e = d(r, c₀):
--   * `correct`: if 2e + α < d, the sent word c₀ is accepted;
--   * `no-wrong`: if 2e ≤ d + α, no other codeword is accepted.
-- Both follow from the triangle inequality: d(r, c′) ≥ d − e for c′ ≠ c₀.
-- Between the radii the decoder may erase but never miscorrects; this is
-- the outer-symbol ternary outcome (correct / erasure / wrong) used with
-- errors-and-erasures decoding (`Coding.ErrorsErasures`).
open import Relation.Binary.Definitions using (DecidableEquality)
module Coding.DistanceGap {a} {A : Set a} (_≟_ : DecidableEquality A) where

open import Data.Nat.Base using (ℕ; _+_; _≤_; _<_; _∸_)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec)
open import Data.Empty using (⊥)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; subst; cong)
open import Coding.HammingDistance _≟_ using (distance; distance-sym; triangle′)
open import Coding.UniqueDecoding _≟_ using (module Code)

module Gap {m k} {M : Set m} (encode : M → Vec A k) where
  open Code encode using (DistanceAtLeast)

  Accepts : ℕ → Vec A k → M → Set m
  Accepts α r x = ∀ y → (x ≡ y → ⊥) → distance r (encode x) + α < distance r (encode y)

  private
    -- d(r, c′) ≥ d − e for c′ ≠ c₀.
    far-from : ∀ d → DistanceAtLeast d → ∀ r x y → (x ≡ y → ⊥) → d ≤ distance r (encode x) + distance r (encode y)
    far-from d far r x y ne with N.<-≤-connex (distance (encode x) (encode y)) d
    ... | inj₁ close = Data.Empty.⊥-elim (ne (far x y close))
      where import Data.Empty
    ... | inj₂ big = N.≤-trans big (N.≤-trans (triangle′ (encode x) r (encode y))
            (N.≤-reflexive (cong (_+ distance r (encode y)) (distance-sym (encode x) r))))

  correct : ∀ d α → DistanceAtLeast d → ∀ r x → distance r (encode x) + distance r (encode x) + α < d → Accepts α r x
  correct d α far r x small y ne =
    N.+-cancelˡ-< e (e + α) (distance r (encode y))
      (N.<-≤-trans (subst (_< d) (N.+-assoc e e α) small) (far-from d far r x y ne))
    where e = distance r (encode x)

  no-wrong : ∀ d α → DistanceAtLeast d → ∀ r x → distance r (encode x) + distance r (encode x) ≤ d + α →
    ∀ y → (x ≡ y → ⊥) → Accepts α r y → ⊥
  no-wrong d α far r x small y ne acc = N.<⇒≱ chain N.≤-refl
    where
    e = distance r (encode x)
    e′ = distance r (encode y)
    -- e′ + α < e, d ≤ e + e′, 2e ≤ d + α: d + α ≤ e + e′ + α < e + e ≤ d + α.
    chain : d + α < d + α
    chain = N.<-≤-trans
      (N.≤-<-trans (N.+-monoˡ-≤ α (far-from d far r x y ne))
        (N.≤-<-trans (N.≤-reflexive (N.+-assoc e e′ α)) (N.+-monoʳ-< e (acc x (λ eq → ne (sym eq))))))
      small
