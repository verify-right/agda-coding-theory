{-# OPTIONS --safe --without-K #-}
-- Residual-weight counts for the certified [51,41] quantizer.
module Coding.KaikkonenResidual where

open import Data.Nat.Base using (ℕ; _≡ᵇ_; _^_)
open import Data.Integer.Base using (+_; _*_)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Binary.PropositionalEquality using (_≡_; cong; trans)
open import Coding.Binary using (_⊞_; apply)
open import Coding.Covering using (module Covering)
open import Coding.Krawtchouk using (total; total-cong)
open import Coding.KaikkonenRosendahl
  using (H; covering; leaders; residual-weight; residual-law)
open import Probability.FixedWeight using (weight; weight-cong)

-- The existing leader-weight count is the actual quantization residual.
-- Both summands are given to `total-cong`. If Agda has to infer them, it
-- compares the two sums by evaluating `total 51`, which has 2⁵¹ terms.
actual-residual-law : ∀ j →
  total 51 (λ v → if weight (v ⊞ Covering.quantize covering v) ≡ᵇ j then + 1 else + 0)
    ≡ + (2 ^ 41) * leaders j
actual-residual-law j = trans
  (total-cong 51
    {f = λ v → if weight (v ⊞ Covering.quantize covering v) ≡ᵇ j then + 1 else + 0}
    {g = λ v → residual-weight j (apply H v)}
    (λ v → cong (λ z → if z ≡ᵇ j then + 1 else + 0)
      (weight-cong (Covering.residual covering v))))
  (residual-law j)
