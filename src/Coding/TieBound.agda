{-# OPTIONS --safe --without-K #-}
-- Failure counts of a nearest-codeword decoder with uniform tie-breaking.
--
-- Fix a sent codeword and a finite list of error patterns. For each
-- pattern the decoder outcome is `lost` (some other codeword is strictly
-- closer) or `tied k` (the sent codeword and k others are nearest). With
-- ties broken uniformly the decoder succeeds with probability 1/(k + 1).
-- Write C for the number of patterns, F for the number lost, T for the
-- sum of k over tied patterns and S for the expected number of successes.
--
-- `guarded`: if F ≤ U, T ≤ K, U ≤ C and K ≥ 0, then with z = C − U,
--   z²·(z + K) ≤ (z + K)²·S;
-- `guarded-positive`: z² ≤ (z + K)·S when z + K > 0, so the expected
-- number of failures C − S is at most C − z²/(z + K).
-- This is the Cauchy–Schwarz step of ePrint 2026/461, Appendix D.1, with
-- the hypothesis U ≤ C made explicit. Without it the right side can be
-- negative or exceed C. The proof uses the tangent-line inequality
--   2az − m·z² ≤ a²/m   for m ≥ 1, z ≥ 0   ((a − m z)² ≥ 0),
-- once per tied pattern with a = z + K; it is the finite Cauchy–Schwarz
-- inequality (Σ m·a_m)(Σ a_m/m) ≥ (Σ a_m)² with the optimal multiplier
-- fixed in advance. Equality needs F = U, T = K and every tied pattern
-- with exactly m = (z + K)/z nearest codewords.
--
-- `halves`: 2·(C − S) ≤ 2F + T, since a pattern tied with k others fails
-- with probability k/(k + 1) ≤ k/2 (`half-share`). This is the bound
-- 254·N_{w,1} + 127·M_{w,1} of the same proof.
--
-- `lost-fail`: F ≤ C − S, since a pattern with a strictly closer codeword
-- always fails.
module Coding.TieBound where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (+_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; -_; _≤_; 1/_; _/_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

data Outcome : Set where
  lost : Outcome
  tied : ℕ → Outcome

-- ℕ as ℚ, by repeated addition of 1.
⟦_⟧ : ℕ → ℚ
⟦ zero ⟧ = 0ℚ
⟦ suc n ⟧ = 1ℚ + ⟦ n ⟧

nonnegative : ∀ n → 0ℚ ≤ ⟦ n ⟧
nonnegative zero = QP.≤-refl
nonnegative (suc n) = QP.≤-trans (QP.<⇒≤ (QP.positive⁻¹ 1ℚ)) (subst (_≤ 1ℚ + ⟦ n ⟧) (QP.+-identityʳ 1ℚ) (QP.+-monoʳ-≤ 1ℚ (nonnegative n)))

positive : ∀ k → ℚ.Positive ⟦ suc k ⟧
positive k = ℚ.positive (QP.<-≤-trans (QP.positive⁻¹ 1ℚ) (subst (_≤ 1ℚ + ⟦ k ⟧) (QP.+-identityʳ 1ℚ) (QP.+-monoʳ-≤ 1ℚ (nonnegative k))))

-- 1/(k + 1).
inverse : ℕ → ℚ
inverse k = (1/ ⟦ suc k ⟧) ⦃ QP.pos⇒nonZero ⟦ suc k ⟧ ⦃ positive k ⦄ ⦄

-- Success probability under uniform tie-breaking.
success : Outcome → ℚ
success lost = 0ℚ
success (tied k) = inverse k

-- Statistics of a list of outcomes, as rationals.
size : List Outcome → ℚ
size [] = 0ℚ
size (o ∷ os) = 1ℚ + size os

losses : List Outcome → ℚ
losses [] = 0ℚ
losses (lost ∷ os) = 1ℚ + losses os
losses (tied k ∷ os) = losses os

-- Number of tied patterns.
ties : List Outcome → ℚ
ties [] = 0ℚ
ties (lost ∷ os) = ties os
ties (tied k ∷ os) = 1ℚ + ties os

-- Σ k over tied patterns: the other nearest codewords.
others : List Outcome → ℚ
others [] = 0ℚ
others (lost ∷ os) = others os
others (tied k ∷ os) = (⟦ suc k ⟧ - 1ℚ) + others os

successes : List Outcome → ℚ
successes [] = 0ℚ
successes (o ∷ os) = success o + successes os

-- Expected number of failures, C − S.
failures : List Outcome → ℚ
failures os = size os - successes os

------------------------------------------------------------------------
-- Order lemmas.

private
  -- p·q ≥ 0 for p, q ≥ 0.
  product : ∀ {p q} → 0ℚ ≤ p → 0ℚ ≤ q → 0ℚ ≤ p * q
  product {p} {q} hp hq = QP.nonNegative⁻¹ (p * q) {{QP.nonNeg*nonNeg⇒nonNeg p {{ℚ.nonNegative hp}} q {{ℚ.nonNegative hq}}}}

  square : ∀ p → 0ℚ ≤ p * p
  square p with QP.∣p∣≡p∨∣p∣≡-p p
  ... | inj₁ e = subst (λ q → 0ℚ ≤ q * q) e (product (QP.0≤∣p∣ p) (QP.0≤∣p∣ p))
  ... | inj₂ e = subst (0ℚ ≤_) (trans (cong (λ q → q * q) e) (neg-square p)) (product (QP.0≤∣p∣ p) (QP.0≤∣p∣ p))
    where
    neg-square : ∀ p → (- p) * (- p) ≡ p * p
    neg-square = solve-∀

  -- x ≤ x + y for y ≥ 0.
  grow : ∀ x {y} → 0ℚ ≤ y → x ≤ x + y
  grow x {y} h = subst (_≤ x + y) (QP.+-identityʳ x) (QP.+-monoʳ-≤ x h)

  -- r·p ≤ r·q for r ≥ 0 and p ≤ q.
  scale : ∀ {r p q} → 0ℚ ≤ r → p ≤ q → r * p ≤ r * q
  scale {r} hr = QP.*-monoˡ-≤-nonNeg r {{ℚ.nonNegative hr}}

-- The tangent line of 1/m at 1/t, scaled: 2az − m·z² ≤ a²/m for m > 0.
tangent : ∀ a z k → (+ 2 / 1) * a * z - ⟦ suc k ⟧ * z * z ≤ a * a * inverse k
tangent a z k =
  subst (_≤ a * a * i) (trans (cong (λ u → (+ 2 / 1 * a * z - m * z * z) * u) (QP.*-inverseʳ m ⦃ QP.pos⇒nonZero m ⦃ positive k ⦄ ⦄)) (QP.*-identityʳ _))
  (subst (λ r → (+ 2 / 1 * a * z - m * z * z) * (m * i) ≤ r) (sym (identity a z m i))
    (grow _ (product (square (a - m * z)) (QP.nonNegative⁻¹ i ⦃ QP.pos⇒nonNeg i ⦃ QP.1/pos⇒pos m ⦃ positive k ⦄ ⦄ ⦄))))
  where
  m = ⟦ suc k ⟧
  i = inverse k
  identity : ∀ a z m i → a * a * i ≡ (+ 2 / 1 * a * z - m * z * z) * (m * i) + (a - m * z) * (a - m * z) * i
  identity = solve-∀

two : ℚ
two = + 2 / 1

-- Summed over the tied patterns, with A = ties and T = others:
--   2az·A − z²·(A + T) ≤ a²·S.
tangents : ∀ a z os → two * a * z * ties os - z * z * (ties os + others os) ≤ a * a * successes os
tangents a z [] = QP.≤-reflexive (empty a z)
  where
  empty : ∀ a z → two * a * z * 0ℚ - z * z * (0ℚ + 0ℚ) ≡ a * a * 0ℚ
  empty = solve-∀
tangents a z (lost ∷ os) = subst (two * a * z * ties os - z * z * (ties os + others os) ≤_) (cong (a * a *_) (sym (QP.+-identityˡ (successes os)))) (tangents a z os)
tangents a z (tied k ∷ os) =
  subst₂ _≤_ (sym (split two a z (ties os) (others os) ⟦ suc k ⟧)) (sym (QP.*-distribˡ-+ (a * a) (inverse k) (successes os)))
    (QP.+-mono-≤ (tangent a z k) (tangents a z os))
  where
  split : ∀ two a z t o m → two * a * z * (1ℚ + t) - z * z * ((1ℚ + t) + ((m - 1ℚ) + o))
                          ≡ (two * a * z - m * z * z) + (two * a * z * t - z * z * (t + o))
  split = solve-∀

-- C = F + A.
partition : ∀ os → size os ≡ losses os + ties os
partition [] = refl
partition (lost ∷ os) = trans (cong (λ x → 1ℚ + x) (partition os)) (sym (QP.+-assoc 1ℚ (losses os) (ties os)))
partition (tied k ∷ os) = trans (cong (λ x → 1ℚ + x) (partition os)) (swap (losses os) (ties os))
  where
  swap : ∀ f t → 1ℚ + (f + t) ≡ f + (1ℚ + t)
  swap = solve-∀

private
  -- 0 ≤ q − p from p ≤ q.
  gap : ∀ {p q} → p ≤ q → 0ℚ ≤ q - p
  gap {p} {q} h = subst (_≤ q - p) (QP.+-inverseʳ p) (QP.+-monoˡ-≤ (- p) h)

  -- r − q ≤ r − p from p ≤ q.
  minus : ∀ r {p q} → p ≤ q → r - q ≤ r - p
  minus r h = QP.+-monoʳ-≤ r (QP.neg-antimono-≤ h)

-- If F ≤ U ≤ C, T ≤ K and K ≥ 0, then z²·(z + K) ≤ (z + K)²·S with z = C − U.
guarded : ∀ os U K → losses os ≤ U → others os ≤ K → U ≤ size os → 0ℚ ≤ K →
  (size os - U) * (size os - U) * ((size os - U) + K) ≤ ((size os - U) + K) * ((size os - U) + K) * successes os
guarded os U K F≤U T≤K U≤C 0≤K = QP.≤-trans middle (tangents a z os)
  where
  z = size os - U
  a = z + K
  A = ties os
  T = others os
  0≤z : 0ℚ ≤ z
  0≤z = gap U≤C
  -- A = C − F ≥ C − U = z.
  z≤A : z ≤ A
  z≤A = subst (z ≤_) (ties-from (size os) (losses os) A (partition os)) (minus (size os) F≤U)
    where
    ties-from : ∀ c f t → c ≡ f + t → c - f ≡ t
    ties-from c f t e = trans (cong (_- f) e) (cancel f t)
      where
      cancel : ∀ f t → (f + t) - f ≡ t
      cancel = solve-∀
  coefficient : 0ℚ ≤ z * (z + two * K)
  coefficient = product 0≤z (QP.+-mono-≤ 0≤z (product (QP.nonNegative⁻¹ two ⦃ _ ⦄) 0≤K))
  middle : z * z * a ≤ two * a * z * A - z * z * (A + T)
  middle = subst₂ _≤_ (lower z K) (upper z K A T)
    (QP.+-mono-≤ (scale coefficient z≤A) (QP.neg-antimono-≤ (scale (product 0≤z 0≤z) T≤K)))
    where
    lower : ∀ z K → z * (z + two * K) * z - z * z * K ≡ z * z * (z + K)
    lower = solve-∀
    upper : ∀ z K A T → z * (z + two * K) * A - z * z * T ≡ two * (z + K) * z * A - z * z * (A + T)
    upper = solve-∀

-- When z + K > 0: z² ≤ (z + K)·S, i.e. C − S ≤ C − z²/(z + K).
guarded-positive : ∀ os U K → losses os ≤ U → others os ≤ K → U ≤ size os → 0ℚ ≤ K →
  ℚ.Positive ((size os - U) + K) →
  (size os - U) * (size os - U) ≤ ((size os - U) + K) * successes os
guarded-positive os U K F≤U T≤K U≤C 0≤K a>0 =
  QP.*-cancelʳ-≤-pos a ⦃ a>0 ⦄ (subst (z * z * a ≤_) (reorder a (successes os)) (guarded os U K F≤U T≤K U≤C 0≤K))
  where
  z = size os - U
  a = z + K
  reorder : ∀ a s → a * a * s ≡ a * s * a
  reorder = solve-∀

------------------------------------------------------------------------
-- The bound F + T/2.

-- A pattern tied with k other codewords fails with probability
-- k/(k + 1) ≤ k/2:  2·(1 − 1/(k + 1)) ≤ k.
half-share : ∀ k → two * (1ℚ - inverse k) ≤ ⟦ k ⟧
half-share k = subst (two * (1ℚ - i) ≤_) (equation (QP.*-inverseʳ m ⦃ QP.pos⇒nonZero m ⦃ positive k ⦄ ⦄))
  (grow (two * (1ℚ - i)) (square-like k))
  where
  m = ⟦ suc k ⟧
  i = inverse k
  x = ⟦ k ⟧
  i≥0 : 0ℚ ≤ i
  i≥0 = QP.nonNegative⁻¹ i ⦃ QP.pos⇒nonNeg i ⦃ QP.1/pos⇒pos m ⦃ positive k ⦄ ⦄ ⦄
  -- k(k − 1)·i ≥ 0 for natural k.
  square-like : ∀ k → 0ℚ ≤ ⟦ k ⟧ * (⟦ k ⟧ - 1ℚ) * i
  square-like zero = QP.≤-reflexive (sym (zero-left (0ℚ - 1ℚ) i))
    where
    zero-left : ∀ a b → 0ℚ * a * b ≡ 0ℚ
    zero-left = solve-∀
  square-like (suc j) = subst (λ t → 0ℚ ≤ ⟦ suc j ⟧ * t * i) (sym (pred-of ⟦ j ⟧))
    (product (product (nonnegative (suc j)) (nonnegative j)) i≥0)
    where
    pred-of : ∀ x → (1ℚ + x) - 1ℚ ≡ x
    pred-of = solve-∀
  -- 2(1 − i) + k(k − 1)i = k + (k − 2)((1 + k)i − 1), and (1 + k)i = 1.
  equation : (1ℚ + x) * i ≡ 1ℚ → two * (1ℚ - i) + x * (x - 1ℚ) * i ≡ x
  equation e = trans (identity x i) (trans (cong (λ u → x + (x - two) * (u - 1ℚ)) e) (tidy x))
    where
    identity : ∀ x i → (1ℚ + 1ℚ) * (1ℚ - i) + x * (x - 1ℚ) * i ≡ x + (x - (1ℚ + 1ℚ)) * ((1ℚ + x) * i - 1ℚ)
    identity = solve-∀
    tidy : ∀ x → x + (x - (1ℚ + 1ℚ)) * (1ℚ - 1ℚ) ≡ x
    tidy = solve-∀

-- 2·(C − S) ≤ 2F + T: expected failures are at most F + T/2.
halves : ∀ os → two * failures os ≤ two * losses os + others os
halves os = subst (_≤ two * losses os + others os) (sym (split-failures os)) (go os)
  where
  shares : List Outcome → ℚ
  shares [] = 0ℚ
  shares (o ∷ os) = two * (1ℚ - success o) + shares os
  split-failures : ∀ os → two * failures os ≡ shares os
  split-failures [] = solve-zero
    where
    solve-zero : two * (0ℚ - 0ℚ) ≡ 0ℚ
    solve-zero = refl
  split-failures (o ∷ os) = trans (step (size os) (successes os) (success o)) (cong (λ r → two * (1ℚ - success o) + r) (split-failures os))
    where
    step : ∀ c s v → (1ℚ + 1ℚ) * ((1ℚ + c) - (v + s)) ≡ (1ℚ + 1ℚ) * (1ℚ - v) + (1ℚ + 1ℚ) * (c - s)
    step = solve-∀
  go : ∀ os → shares os ≤ two * losses os + others os
  go [] = QP.≤-refl
  go (lost ∷ os) = subst (two * (1ℚ - 0ℚ) + shares os ≤_) (lost-step (losses os) (others os)) (QP.+-monoʳ-≤ (two * (1ℚ - 0ℚ)) (go os))
    where
    lost-step : ∀ f t → (1ℚ + 1ℚ) * (1ℚ - 0ℚ) + ((1ℚ + 1ℚ) * f + t) ≡ (1ℚ + 1ℚ) * (1ℚ + f) + t
    lost-step = solve-∀
  go (tied k ∷ os) = subst (two * (1ℚ - inverse k) + shares os ≤_) (tied-step ⟦ k ⟧ (losses os) (others os))
    (QP.+-mono-≤ (half-share k) (go os))
    where
    tied-step : ∀ x f t → x + ((1ℚ + 1ℚ) * f + t) ≡ (1ℚ + 1ℚ) * f + (((1ℚ + x) - 1ℚ) + t)
    tied-step = solve-∀

------------------------------------------------------------------------
-- The embedding ℕ → ℚ.

⟦+⟧ : ∀ a b → ⟦ a ℕ.+ b ⟧ ≡ ⟦ a ⟧ + ⟦ b ⟧
⟦+⟧ zero b = sym (QP.+-identityˡ ⟦ b ⟧)
⟦+⟧ (suc a) b = trans (cong (λ q → 1ℚ + q) (⟦+⟧ a b)) (sym (QP.+-assoc 1ℚ ⟦ a ⟧ ⟦ b ⟧))

⟦≤⟧ : ∀ {a b} → a ℕ.≤ b → ⟦ a ⟧ ≤ ⟦ b ⟧
⟦≤⟧ {zero} {b} _ = nonnegative b
⟦≤⟧ {suc a} {suc b} (ℕ.s≤s h) = QP.+-monoʳ-≤ 1ℚ (⟦≤⟧ h)

-- Every lost pattern fails: F ≤ C − S.
lost-fail : ∀ os → losses os ≤ failures os
lost-fail os = subst (losses os ≤_) (sym (form os)) (go os)
  where
  -- C − S = Σ (1 − success).
  shares : List Outcome → ℚ
  shares [] = 0ℚ
  shares (o ∷ os) = (1ℚ - success o) + shares os
  form : ∀ os → failures os ≡ shares os
  form [] = refl
  form (o ∷ os) = trans (step (size os) (successes os) (success o)) (cong (λ r → (1ℚ - success o) + r) (form os))
    where
    step : ∀ c s v → (1ℚ + c) - (v + s) ≡ (1ℚ - v) + (c - s)
    step = solve-∀
  go : ∀ os → losses os ≤ shares os
  go [] = QP.≤-refl
  go (lost ∷ os) = QP.+-monoʳ-≤ (1ℚ - 0ℚ) (go os)
  go (tied k ∷ os) = subst (_≤ (1ℚ - inverse k) + shares os) (QP.+-identityˡ (losses os))
    (QP.+-mono-≤ (gap′ (inverse≤1 k)) (go os))
    where
    gap′ : ∀ {p} → p ≤ 1ℚ → 0ℚ ≤ 1ℚ - p
    gap′ {p} h = subst (_≤ 1ℚ - p) (QP.+-inverseʳ p) (QP.+-monoˡ-≤ (- p) h)
    -- 1/(k + 1) ≤ 1: (k + 1)·(1/(k + 1)) = 1 and k + 1 ≥ 1.
    inverse≤1 : ∀ k → inverse k ≤ 1ℚ
    inverse≤1 k = subst (inverse k ≤_) (QP.*-inverseʳ m ⦃ QP.pos⇒nonZero m ⦃ positive k ⦄ ⦄)
      (subst (_≤ m * inverse k) (QP.*-identityˡ (inverse k))
        (QP.*-monoʳ-≤-nonNeg (inverse k) ⦃ QP.pos⇒nonNeg (inverse k) ⦃ QP.1/pos⇒pos m ⦃ positive k ⦄ ⦄ ⦄
          (grow′ (nonnegative k))))
      where
      m = ⟦ suc k ⟧
      grow′ : 0ℚ ≤ ⟦ k ⟧ → 1ℚ ≤ 1ℚ + ⟦ k ⟧
      grow′ h = subst (_≤ 1ℚ + ⟦ k ⟧) (QP.+-identityʳ 1ℚ) (QP.+-monoʳ-≤ 1ℚ h)
