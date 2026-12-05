{-# OPTIONS --safe --without-K #-}
-- Uniform pushforward through a systematic parity-check matrix.
--
-- For H = [I_m | M] (m × (m + k)), H(p, u) = p ⊕ Mu (`apply-systematic`).
-- For fixed u, p ↦ p ⊕ Mu is a translation, so every syndrome has exactly
-- 2ᵏ preimages: for any f respecting pointwise equality,
--   Σ_{v ∈ 𝔽₂^(m+k)} f(Hv) = 2ᵏ · Σ_{s ∈ 𝔽₂^m} f(s)        (`pushforward`).
-- A uniform input therefore has a uniform syndrome. With a covering
-- certificate (`Coding.Covering`) and f(s) = [|leader s| = j], this gives
-- the exact law of the quantization residual weight.
module Coding.Systematic where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Fin.Base as F using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂)
open import Coding.Binary using (Word; Matrix; apply; apply-cong; dot; cat; dot-cat; dot-unit; dot-comm; delta; _⊞_; _≐_; _xor_)
open import Coding.Krawtchouk using (total; total-cong)
open import Probability.FixedWeight using (cons)

Respects : ∀ {m} → (Word m → ℤ) → Set
Respects {m} f = ∀ {a b : Word m} → a ≐ b → f a ≡ f b

private
  tail : ∀ {m} → Word (suc m) → Word m
  tail a i = a (F.suc i)

  respects-cons : ∀ {m} {f : Word (suc m) → ℤ} → Respects f → ∀ b → Respects (λ p → f (cons b p))
  respects-cons r b e = r (λ { F.zero → refl ; (F.suc i) → e i })

-- Σ over 𝔽₂^(m+k) is the iterated sum over the two blocks.
total-cat : ∀ m k (f : Word (m ℕ.+ k) → ℤ) → Respects f →
  total (m ℕ.+ k) f ≡ total m (λ p → total k (λ u → f (cat p u)))
total-cat zero k f r = total-cong k (λ u → r (λ i → refl))
total-cat (suc m) k f r = cong₂ ℤ._+_ (half false) (half true)
  where
  half : ∀ b → total (m ℕ.+ k) (λ z → f (cons b z)) ≡ total m (λ p → total k (λ u → f (cat (cons b p) u)))
  half b = trans (total-cat m k (λ z → f (cons b z)) (respects-cons r b))
    (total-cong m (λ p → total-cong k (λ u → r (λ { F.zero → refl ; (F.suc i) → refl }))))

-- Translation invariance.
translate : ∀ m (f : Word m → ℤ) → Respects f → ∀ t → total m (λ p → f (p ⊞ t)) ≡ total m f
translate zero f r t = r (λ ())
translate (suc m) f r t with t F.zero in t0
... | false = cong₂ ℤ._+_ (step false) (step true)
  where
  step : ∀ b → total m (λ p → f (cons b p ⊞ t)) ≡ total m (λ p → f (cons b p))
  step b = trans (total-cong m (λ p → r (λ { F.zero → trans (cong (b xor_) t0) (xor-f b) ; (F.suc i) → refl })))
    (translate m (λ p → f (cons b p)) (respects-cons r b) (tail t))
    where
    xor-f : ∀ b → b xor false ≡ b
    xor-f false = refl
    xor-f true = refl
... | true = trans (cong₂ ℤ._+_ (step false) (step true)) (ZP.+-comm (total m (λ p → f (cons true p))) (total m (λ p → f (cons false p))))
  where
  step : ∀ b → total m (λ p → f (cons b p ⊞ t)) ≡ total m (λ p → f (cons (Data.Bool.Base.not b) p))
  step b = trans (total-cong m (λ p → r (λ { F.zero → trans (cong (b xor_) t0) (xor-t b) ; (F.suc i) → refl })))
    (translate m (λ p → f (cons (Data.Bool.Base.not b) p)) (respects-cons r _) (tail t))
    where
    import Data.Bool.Base
    xor-t : ∀ b → b xor true ≡ Data.Bool.Base.not b
    xor-t false = refl
    xor-t true = refl

total-const : ∀ k c → total k (λ _ → c) ≡ + (2 ^ k) ℤ.* c
total-const zero c = sym (ZP.*-identityˡ c)
total-const (suc k) c = trans (cong₂ ℤ._+_ (total-const k c) (total-const k c))
  (trans (sym (ZP.*-distribʳ-+ c (+ (2 ^ k)) (+ (2 ^ k))))
    (cong (ℤ._* c) (cong +_ (cong (2 ^ k ℕ.+_) (sym (ℕ+0 (2 ^ k)))))))
  where
  ℕ+0 : ∀ n → n ℕ.+ 0 ≡ n
  ℕ+0 = Data.Nat.Properties.+-identityʳ
    where import Data.Nat.Properties

-- H = [I | M].
systematic : ∀ {m k} → Matrix m k → Matrix m (m ℕ.+ k)
systematic M i = cat (delta i) (M i)

apply-systematic : ∀ {m k} (M : Matrix m k) p u → apply (systematic M) (cat p u) ≐ (p ⊞ apply M u)
apply-systematic M p u i = trans (dot-cat (delta i) p (M i) u)
  (cong (_xor dot (M i) u) (trans (dot-comm (delta i) p) (dot-unit p i)))

total-+ : ∀ k (f g : Word k → ℤ) → total k (λ u → f u ℤ.+ g u) ≡ total k f ℤ.+ total k g
total-+ zero f g = refl
total-+ (suc k) f g = trans (cong₂ ℤ._+_ (total-+ k (λ z → f (cons false z)) (λ z → g (cons false z))) (total-+ k (λ z → f (cons true z)) (λ z → g (cons true z))))
  (Add.medial (total k (λ z → f (cons false z))) (total k (λ z → g (cons false z))) (total k (λ z → f (cons true z))) (total k (λ z → g (cons true z))))
  where
  import Algebra.Properties.CommutativeSemigroup ZP.+-commutativeSemigroup as Add

total-swap : ∀ m k (g : Word m → Word k → ℤ) →
  total m (λ p → total k (g p)) ≡ total k (λ u → total m (λ p → g p u))
total-swap zero k g = refl
total-swap (suc m) k g = trans (cong₂ ℤ._+_ (total-swap m k _) (total-swap m k _))
  (sym (total-+ k _ _))

pushforward : ∀ m k (M : Matrix m k) (f : Word m → ℤ) → Respects f →
  total (m ℕ.+ k) (λ v → f (apply (systematic M) v)) ≡ + (2 ^ k) ℤ.* total m f
pushforward m k M f r =
  trans (total-cat m k (λ v → f (apply (systematic M) v)) (λ {a} {b} e → r (apply-cong (systematic M) a b e)))
  (trans (total-cong m (λ p → total-cong k (λ u → r (apply-systematic M p u))))
  (trans (total-swap m k (λ p u → f (p ⊞ apply M u)))
  (trans (total-cong k (λ u → translate m f r (apply M u)))
  (total-const k (total m f)))))
