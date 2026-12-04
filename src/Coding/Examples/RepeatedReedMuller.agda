{-# OPTIONS --safe --without-K #-}
-- Arithmetic certificates for ePrint 2026/461, Theorem 2, Equation (10),
-- for the [128s, 8, 64s] code (RM(1,7) with every coordinate repeated s
-- times), checked by evaluation.
--
-- Counts, with h = 32s, d = 64s and C = C(128s, w):
--   N₁ = Σ_{u > h} C(d, u)·C(d, w − u)    (one weight-d competitor strictly closer)
--   M₁ = C(d, h)·C(d, w − h)              (one weight-d competitor tied)
--   N₂ = the paper's Eq. (24)             (two competitors c, c′ with
--                                          |c ∧ c′| = h, both strictly closer)
-- Equation (10) bounds the expected number of failures by
--   E = C − z²/(z + K),   z = C − U,  U = 254·N₁,  K = 254·M₁,
-- whenever N₁ < C (as printed) and U + K/2 > C.
--
-- Facts checked here:
--   * `printed-applies`: at s = 3, w = 169 the printed case applies:
--     N₁ < C and 2U + K > 2C, while U > C (so z < 0);
--   * `tau-at-least`: E < C at w = 171, so τ ≥ 171 and w = 169 lies in
--     the printed range 40s + 2 ≤ w ≤ τ;
--   * `below-bonferroni`: E < L with L = U − 32004·N₂.
-- `Coding.TieOutcomes.Certified.lower` gives L ≤ (expected failures) for
-- any code, with U = Σ_c #{e : c closer} and 32004·N₂ = Σ_{c<c′} #{e : c, c′
-- closer}. These two identities for the repeated RM(1,7) code (its 254
-- codewords of weight 64s, the 127 complementary pairs that are never both
-- closer, and the 32004 other pairs with |c ∧ c′| = 32s) are derived in
-- the paper's Appendix D.1 and are not formalized here. Given them, the
-- printed bound at s = 3, w = 169 is false.
--   * `negative`: at s = 1, w = 53 the printed E is negative.
--   * `below-chung-erdos`, `below-chung-erdos-52`: at s = 3, w = 169 and
--     s = 1, w = 52 the printed case applies, E ≥ 0, and E < U²/(U + 2P)
--     with P = 32004·N₂. `Coding.ChungErdos.chung-erdos` gives
--     U² ≤ F·(U + 2P) ≤ (expected failures)·(U + 2P) for any code, so
--     given the same count identities the printed bound is false at both
--     points (E/C = 0.0947 against 0.6608, and 0.1089 against 0.7985).
--   * `below-dawson-sankoff`, `below-dawson-sankoff-52`: the same with the
--     Dawson–Sankoff bound (2rU − 2P)/(r(r + 1)) of
--     `Coding.ChungErdos.dawson-sankoff`, r = 2 and r = 3: 0.6873 and 0.7990.
module Coding.Examples.RepeatedReedMuller where

open import Data.Nat.Base
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- C(n, k) by the multiplicative formula; each division is exact.
binom : ℕ → ℕ → ℕ
binom n k = go k 0 1
  where
  go : ℕ → ℕ → ℕ → ℕ
  go zero i acc = acc
  go (suc r) i acc = go r (suc i) ((acc * (n ∸ i)) / suc i)

-- Σ_{i = a}^{b} f(i).
range : ℕ → ℕ → (ℕ → ℕ) → ℕ
range a b f = go (suc b ∸ a) a
  where
  go : ℕ → ℕ → ℕ
  go zero i = 0
  go (suc r) i = f i + go r (suc i)

module Counts (s w : ℕ) where
  h d C : ℕ
  h = 32 * s
  d = 64 * s
  C = binom (128 * s) w

  N₁ M₁ N₂ : ℕ
  N₁ = range (suc h) d λ u → if u ≤ᵇ w then binom d u * binom d (w ∸ u) else 0
  M₁ = binom d h * binom d (w ∸ h)
  N₂ = range 1 h λ u₁ → binom h u₁ * range (suc h ∸ u₁) h λ u₂ → binom h u₂ * range (suc h ∸ u₂) h λ u₃ →
    if (u₁ + u₂ + u₃ ≤ᵇ w) ∧ (w ∸ (u₁ + u₂ + u₃) ≤ᵇ h) then binom h u₃ * binom h (w ∸ (u₁ + u₂ + u₃)) else 0

  U K : ℕ
  U = 254 * N₁
  K = 254 * M₁

  -- With U > C, write z = −y, y = U − C. Then z + K = K − y and
  -- E = C − y²/(K − y).
  y : ℕ
  y = U ∸ C

  -- E < C (for K > y): y² > 0.
  -- E < L ⇔ C·(K − y) − y² < L·(K − y).
  L : ℕ
  L = U ∸ 32004 * N₂

-- Binomial sanity checks.
binom-check : binom 10 3 ≡ 120
binom-check = refl

module At-169 = Counts 3 169
module At-171 = Counts 3 171

printed-applies : ((At-169.N₁ <ᵇ At-169.C) ∧ (2 * At-169.C <ᵇ 2 * At-169.U + At-169.K) ∧ (At-169.C <ᵇ At-169.U) ∧ (At-169.y <ᵇ At-169.K)) ≡ true
printed-applies = refl

tau-at-least : ((At-171.N₁ <ᵇ At-171.C) ∧ (2 * At-171.C <ᵇ 2 * At-171.U + At-171.K) ∧ (At-171.C <ᵇ At-171.U) ∧ (At-171.y <ᵇ At-171.K) ∧ (0 <ᵇ At-171.y)) ≡ true
tau-at-least = refl

-- 32004·N₂ ≤ U, and C·(K − y) < L·(K − y) + y²: the printed E is below L.
below-bonferroni : ((32004 * At-169.N₂ ≤ᵇ At-169.U)
                    ∧ (At-169.C * (At-169.K ∸ At-169.y) <ᵇ At-169.L * (At-169.K ∸ At-169.y) + At-169.y * At-169.y)) ≡ true
below-bonferroni = refl

-- At s = 1, w = 53: z + K > 0 and C·(z + K) < z², so E < 0.
module At-53 = Counts 1 53

negative : ((At-53.C <ᵇ At-53.U) ∧ (At-53.y <ᵇ At-53.K) ∧ (At-53.C * (At-53.K ∸ At-53.y) <ᵇ At-53.y * At-53.y)) ≡ true
negative = refl

-- Chung–Erdős: with Q = U + 2·32004·N₂ and E = C − y²/(K − y),
-- E·Q < U² ⇔ (C·(K − y) − y²)·Q < U²·(K − y); y² ≤ C·(K − y) says E ≥ 0.
module Second (s w : ℕ) where
  open Counts s w public
  Q : ℕ
  Q = U + 2 * (32004 * N₂)

  check : Bool
  check = (N₁ <ᵇ C) ∧ (2 * C <ᵇ 2 * U + K) ∧ (C <ᵇ U) ∧ (y <ᵇ K)
        ∧ (y * y ≤ᵇ C * (K ∸ y)) ∧ ((C * (K ∸ y) ∸ y * y) * Q <ᵇ U * U * (K ∸ y))

below-chung-erdos : Second.check 3 169 ≡ true
below-chung-erdos = refl

below-chung-erdos-52 : Second.check 1 52 ≡ true
below-chung-erdos-52 = refl

-- Control: at s = 3, w = 166 the second printed case does not apply (U < C).
control-166 : Second.check 3 166 ≡ false
control-166 = refl

-- Dawson–Sankoff with r: E·r(r + 1) < 2rU − 2P
-- ⇔ (C·(K − y) − y²)·r(r + 1) < (2rU − 2P)·(K − y).
module Dawson (s w r : ℕ) where
  open Second s w public
  check-ds : Bool
  check-ds = check ∧ (Q ≤ᵇ 2 * r * U + U) ∧ ((C * (K ∸ y) ∸ y * y) * (r * suc r) <ᵇ (2 * r * U ∸ 2 * (32004 * N₂)) * (K ∸ y))

-- 0.0947 < 0.6873 (r = 2) and 0.1089 < 0.7990 (r = 3).
below-dawson-sankoff : Dawson.check-ds 3 169 2 ≡ true
below-dawson-sankoff = refl

below-dawson-sankoff-52 : Dawson.check-ds 1 52 3 ≡ true
below-dawson-sankoff-52 = refl
