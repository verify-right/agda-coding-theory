{-# OPTIONS --safe --without-K #-}
-- Characters of linear images of fixed-weight sources.
--
-- Let X be uniform on weight-k words of 𝔽₂ⁿ, A : 𝔽₂ⁿ → 𝔽₂ᵐ linear and
-- c ∈ 𝔽₂ᵐ. For an observation mask M ∈ 𝔽₂ᵐ,
--   Σ_{|x| = k} (−1)^(M·(c ⊕ Ax)) = (−1)^(M·c) · K_k(|AᵀM|; n)   (`linear`),
-- so E[(−1)^(M·Y)] = (−1)^(M·c)·K_k(|AᵀM|; n)/C(n, k) for Y = c ⊕ AX.
-- Proof: M·(c ⊕ Ax) = M·c ⊕ (AᵀM)·x (`Coding.Binary.adjoint`), and the
-- fixed-weight character depends on AᵀM only through its weight
-- (`Coding.Krawtchouk.character-krawtchouk`).
-- For independent sources X₁ (weight k₁) and X₂ (weight k₂) the double
-- sum factors (`linear₂`):
--   Σ_{x₁, x₂} (−1)^(M·(c ⊕ A₁x₁ ⊕ A₂x₂))
--     = (−1)^(M·c) · K_{k₁}(|A₁ᵀM|; n₁) · K_{k₂}(|A₂ᵀM|; n₂).
-- More sources follow by the same step. M is arbitrary: any parity of any
-- set of output coordinates, not only single coordinates.
module Coding.LinearCharacter where

open import Data.Bool.Base using (if_then_else_)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Integer.Base as ℤ using (ℤ; 0ℤ)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)
open import Coding.Binary using (Word; Matrix; dot; apply; tr; _⊞_; adjoint; dot-add)
open import Coding.Krawtchouk using (total; total-cong; total-scale; ε; ε-xor; scale-if; character; krawtchouk; character-krawtchouk)
open import Probability.FixedWeight using (weight; zeros)

-- Signed count of weight-k x by the parity M·(c ⊕ Ax).
signed : ∀ {m n} (A : Matrix m n) (c M : Word m) → ℕ → ℤ
signed {n = n} A c M k = total n (λ x → if weight x ≡ᵇ k then ε (dot M (c ⊞ apply A x)) else 0ℤ)

-- The sign splits off the offset.
offset : ∀ {m n} (A : Matrix m n) (c M : Word m) k → signed A c M k ≡ ε (dot M c) ℤ.* character (apply (tr A) M) k
offset {n = n} A c M k = trans (total-cong n pt) (total-scale n (ε (dot M c)) _)
  where
  pt : ∀ x → (if weight x ≡ᵇ k then ε (dot M (c ⊞ apply A x)) else 0ℤ)
           ≡ ε (dot M c) ℤ.* (if weight x ≡ᵇ k then ε (dot (apply (tr A) M) x) else 0ℤ)
  pt x = trans (cong (λ b → if weight x ≡ᵇ k then ε b else 0ℤ)
                 (trans (dot-add M c (apply A x)) (cong (dot M c Coding.Binary.xor_) (adjoint A M x))))
           (trans (cong (λ e → if weight x ≡ᵇ k then e else 0ℤ) (ε-xor (dot M c) _))
             (scale-if (ε (dot M c)) (weight x ≡ᵇ k) _))
    where import Coding.Binary

linear : ∀ {m n} (A : Matrix m n) (c M : Word m) k →
  signed A c M k ≡ ε (dot M c) ℤ.* krawtchouk (weight (apply (tr A) M)) (zeros (apply (tr A) M)) k
linear A c M k = trans (offset A c M k) (cong (ε (dot M c) ℤ.*_) (character-krawtchouk (apply (tr A) M) k))

-- Two independent sources.
signed₂ : ∀ {m n₁ n₂} (A₁ : Matrix m n₁) (A₂ : Matrix m n₂) (c M : Word m) → ℕ → ℕ → ℤ
signed₂ {n₁ = n₁} A₁ A₂ c M k₁ k₂ =
  total n₁ (λ x₁ → if weight x₁ ≡ᵇ k₁ then signed A₂ (c ⊞ apply A₁ x₁) M k₂ else 0ℤ)

linear₂ : ∀ {m n₁ n₂} (A₁ : Matrix m n₁) (A₂ : Matrix m n₂) (c M : Word m) k₁ k₂ →
  signed₂ A₁ A₂ c M k₁ k₂ ≡
    ε (dot M c) ℤ.* krawtchouk (weight (apply (tr A₁) M)) (zeros (apply (tr A₁) M)) k₁
      ℤ.* krawtchouk (weight (apply (tr A₂) M)) (zeros (apply (tr A₂) M)) k₂
linear₂ {n₁ = n₁} A₁ A₂ c M k₁ k₂ =
  trans (total-cong n₁ pt)
    (trans (total-scale n₁ K₂ _)
      (trans (cong (K₂ ℤ.*_) (linear A₁ c M k₁)) (ZP.*-comm K₂ _)))
  where
  K₂ = krawtchouk (weight (apply (tr A₂) M)) (zeros (apply (tr A₂) M)) k₂
  pt : ∀ x₁ → (if weight x₁ ≡ᵇ k₁ then signed A₂ (c ⊞ apply A₁ x₁) M k₂ else 0ℤ)
            ≡ K₂ ℤ.* (if weight x₁ ≡ᵇ k₁ then ε (dot M (c ⊞ apply A₁ x₁)) else 0ℤ)
  pt x₁ = trans (cong (λ s → if weight x₁ ≡ᵇ k₁ then s else 0ℤ)
                  (trans (linear A₂ (c ⊞ apply A₁ x₁) M k₂) (ZP.*-comm _ K₂)))
            (scale-if K₂ (weight x₁ ≡ᵇ k₁) _)

------------------------------------------------------------------------
-- Example: n = m = 4, A the cyclic shift, c = 0, M = 1100, k = 2.
-- AᵀM has weight 2, so the sum is K₂(2; 4) = [t²](1 − t)²(1 + t)² = −2.

private
  open import Data.Bool.Base using (Bool; true; false)
  open import Data.Fin.Base using (Fin; zero; suc)
  open import Data.Fin.Properties using (_≟_)
  open import Relation.Nullary.Decidable using (does)
  open import Data.Integer.Base using (-[1+_])

  -- Row i is δ_{i+1 mod 4}: (Ax)ᵢ = x_{i+1}.
  next : Fin 4 → Fin 4
  next zero = suc zero
  next (suc zero) = suc (suc zero)
  next (suc (suc zero)) = suc (suc (suc zero))
  next (suc (suc (suc zero))) = zero
  shift : Matrix 4 4
  shift i j = does (j ≟ next i)
  M₀ : Word 4
  M₀ zero = true
  M₀ (suc zero) = true
  M₀ _ = false

  example : signed shift (λ _ → false) M₀ 2 ≡ -[1+ 1 ]
  example = refl

-- Three independent sources, e.g. HQC noise e′ = x·r₂ ⊕ r₁·y ⊕ e for
-- fixed keys (A₁ = circulant of y, A₂ = circulant of x, A₃ = identity).
signed₃ : ∀ {m n₁ n₂ n₃} (A₁ : Matrix m n₁) (A₂ : Matrix m n₂) (A₃ : Matrix m n₃) (c M : Word m) → ℕ → ℕ → ℕ → ℤ
signed₃ {n₁ = n₁} A₁ A₂ A₃ c M k₁ k₂ k₃ =
  total n₁ (λ x₁ → if weight x₁ ≡ᵇ k₁ then signed₂ A₂ A₃ (c ⊞ apply A₁ x₁) M k₂ k₃ else 0ℤ)

linear₃ : ∀ {m n₁ n₂ n₃} (A₁ : Matrix m n₁) (A₂ : Matrix m n₂) (A₃ : Matrix m n₃) (c M : Word m) k₁ k₂ k₃ →
  signed₃ A₁ A₂ A₃ c M k₁ k₂ k₃ ≡
    ε (dot M c) ℤ.* krawtchouk (weight (apply (tr A₁) M)) (zeros (apply (tr A₁) M)) k₁
      ℤ.* krawtchouk (weight (apply (tr A₂) M)) (zeros (apply (tr A₂) M)) k₂
      ℤ.* krawtchouk (weight (apply (tr A₃) M)) (zeros (apply (tr A₃) M)) k₃
linear₃ {n₁ = n₁} A₁ A₂ A₃ c M k₁ k₂ k₃ =
  trans (total-cong n₁ pt)
    (trans (total-scale n₁ K₂₃ _)
      (trans (cong (K₂₃ ℤ.*_) (linear A₁ c M k₁)) (trans (ZP.*-comm K₂₃ (ε (dot M c) ℤ.* K₁)) (sym (ZP.*-assoc (ε (dot M c) ℤ.* K₁) K₂ K₃)))))
  where
  K₂ = krawtchouk (weight (apply (tr A₂) M)) (zeros (apply (tr A₂) M)) k₂
  K₃ = krawtchouk (weight (apply (tr A₃) M)) (zeros (apply (tr A₃) M)) k₃
  K₂₃ = K₂ ℤ.* K₃
  K₁ = krawtchouk (weight (apply (tr A₁) M)) (zeros (apply (tr A₁) M)) k₁
  pt : ∀ x₁ → (if weight x₁ ≡ᵇ k₁ then signed₂ A₂ A₃ (c ⊞ apply A₁ x₁) M k₂ k₃ else 0ℤ)
            ≡ K₂₃ ℤ.* (if weight x₁ ≡ᵇ k₁ then ε (dot M (c ⊞ apply A₁ x₁)) else 0ℤ)
  pt x₁ = trans (cong (λ s → if weight x₁ ≡ᵇ k₁ then s else 0ℤ)
                  (trans (linear₂ A₂ A₃ (c ⊞ apply A₁ x₁) M k₂ k₃)
                    (trans (ZP.*-assoc (ε (dot M (c ⊞ apply A₁ x₁))) K₂ K₃) (ZP.*-comm _ K₂₃))))
            (scale-if K₂₃ (weight x₁ ≡ᵇ k₁) _)
