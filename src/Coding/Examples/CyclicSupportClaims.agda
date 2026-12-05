{-# OPTIONS --safe --without-K #-}
-- Executable counterexamples to two claims about cyclic supports.
--
-- (1) Distance-two autocorrelation by runs. The claim
--     Δ_S(2) = w − 2c + z₁ (c runs of ones, z₁ zero-runs of length 1)
--     omits singleton one-runs; the correct identity is
--     Δ_S(2) = w − 2c + o₁ + z₁. In ℤ/7, S = {0, 2}: w = 2, c = 2, o₁ = 2,
--     z₁ = 1, and Δ_S(2) = 1, while the claim gives 2 − 4 + 1 = −1.
-- (2) Affine windows (BIKE Appendix C, Eq. 54, verified there only by
--     enumeration for r = 12323, 2900 ≤ m ≤ 4000): for 2 ≤ a ≤ (r−1)/2
--     and m < r/2, |(a·[0, m) + b) ∩ [0, m)| ≤ m/2. In ℤ/13 with m = 6,
--     a = 4, b = 1 the overlap is 4 > 3. (Exhaustive search over primes
--     r < 120 finds no violation of the ⌈m/2⌉ bound when m ≤ r/3.)
module Coding.Examples.CyclicSupportClaims where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _<ᵇ_; _≡ᵇ_)
open import Data.Nat.DivMod using (_%_)
open import Data.List.Base using (List; []; _∷_; upTo; filter; length; any)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.List.Base as L

-- Δ_S(t) = #{x ∈ S : x + t ∈ S} in ℤ/r, written with r = suc r′.
member : ℕ → List ℕ → Bool
member x = any (x ≡ᵇ_)

Δ : ℕ → ℕ → List ℕ → ℕ
Δ r′ t S = length (L.filterᵇ (λ x → member ((x + t) % suc r′) S) S)

distance-two : Δ 6 2 (0 ∷ 2 ∷ []) ≡ 1
distance-two = refl

window-overlap : ℕ → ℕ → ℕ → ℕ → ℕ
window-overlap r′ m a b = length (L.filterᵇ (λ k → ((a * k + b) % suc r′) <ᵇ m) (upTo m))

affine-window : window-overlap 12 6 4 1 ≡ 4
affine-window = refl
