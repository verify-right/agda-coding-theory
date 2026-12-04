{-# OPTIONS --safe --cubical-compatible #-}
-- Unique decoding up to half the minimum distance, for any encoder.
open import Relation.Binary.Definitions using (DecidableEquality)
module Coding.UniqueDecoding {a} {A : Set a} (_≟_ : DecidableEquality A) where

open import Data.Nat.Base using (ℕ; suc; _+_; _≤_; _<_; s≤s)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec)
open import Relation.Binary.PropositionalEquality using (_≡_; trans; sym)
open import Data.Product.Base using (proj₁; proj₂)
open import Coding.HammingDistance _≟_ public

module Code {m k} {M : Set m} (encode : M → Vec A k) where

  -- d bounds the minimum distance from below: codewords closer than d
  -- encode the same message. Stated positively, so no decidable equality
  -- on messages is needed.
  DistanceAtLeast : ℕ → Set m
  DistanceAtLeast d = ∀ x y → distance (encode x) (encode y) < d → x ≡ y

  -- Conversely, a decoder that corrects every pattern of at most t errors
  -- forces minimum distance at least 2t + 1: two codewords within 2t have
  -- a common word within t of both (`between-split`).
  decoder-distance : ∀ t (decode : Vec A k → M) → (∀ w x → distance w (encode x) ≤ t → decode w ≡ x) →
    DistanceAtLeast (suc (t + t))
  decoder-distance t decode correct x y (s≤s close) =
    trans (sym (correct w x near-x)) (correct w y near-y)
    where
    w = between t (encode x) (encode y)
    near-x = proj₁ (between-split t t (encode x) (encode y) close)
    near-y = proj₂ (between-split t t (encode x) (encode y) close)

  -- With minimum distance at least 2t + 1, balls of radius t around
  -- codewords are disjoint.
  module Radius (t : ℕ) (separated : DistanceAtLeast (suc (t + t))) where

    unique : ∀ w x y → distance w (encode x) ≤ t → distance w (encode y) ≤ t → x ≡ y
    unique w x y hx hy = separated x y
      (s≤s (N.≤-trans (triangle (encode x) (encode y) w) (N.+-mono-≤ hx hy)))

    -- Any decoder whose output re-encodes within t of the received word
    -- returns the message, whatever the decoder's algorithm.
    certified : (decode : Vec A k → M) → ∀ w x →
      distance w (encode (decode w)) ≤ t → distance w (encode x) ≤ t → decode w ≡ x
    certified decode w = unique w (decode w)

    -- A nearest-codeword decoder corrects every pattern of at most t errors.
    nearest-correct : (decode : Vec A k → M) →
      (∀ w x → distance w (encode (decode w)) ≤ distance w (encode x)) →
      ∀ w x → distance w (encode x) ≤ t → decode w ≡ x
    nearest-correct decode nearest w x h = unique w (decode w) x (N.≤-trans (nearest w x) h) h
