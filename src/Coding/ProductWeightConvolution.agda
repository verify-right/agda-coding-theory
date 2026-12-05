{-# OPTIONS --safe --without-K #-}
-- The product of `Coding.ProductWeight` is the F₂ group-algebra product.
--
-- Over Fin n, the parity of N_k = #{(i, j) : aᵢ, bⱼ, i ⊕ j = k} is the
-- coefficient of k in the convolution a ⋆ b over F₂
-- (`Fourier.Convolution.convolution`), because the parity map ℕ → F₂ is a
-- semiring homomorphism (`par-+`, `par-*`). Hence (`product-convolution`)
--   product = wt(a ⋆ b),
-- and `product-weight` bounds the Hamming weight of the actual product.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Coding.ProductWeightConvolution (n : ℕ) (_⊕_ : Fin n → Fin n → Fin n) (comm : ∀ i j → i ⊕ j ≡ j ⊕ i) where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _xor_; if_then_else_)
import Data.Bool.Properties as B
open import Data.Nat.Base using (zero; suc; _+_; _*_)
import Data.Fin.Base as F
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (tabulate; allFin)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation using (¬_)
open import Coding.Binary using (R)
open import Algebra.FiniteSums R using (sum; delta)
import Algebra.FiniteSums R as S
open import Fourier.Convolution R using (convolution)
open import Probability.FixedWeight using (total; total-cong; weight)
open import Coding.ProductWeight _≟_ (allFin n) _⊕_ comm

par : ℕ → Bool
par zero = false
par (suc m) = not (par m)

par-+ : ∀ a b → par (a + b) ≡ par a xor par b
par-+ zero b = refl
par-+ (suc a) b = trans (cong not (par-+ a b)) (B.not-distribˡ-xor (par a) (par b))

par-* : ∀ a b → par (a * b) ≡ par a ∧ par b
par-* zero b = refl
par-* (suc a) b = trans (par-+ b (a * b)) (trans (cong (par b xor_) (par-* a b)) (step (par a) (par b)))
  where
  step : ∀ x y → y xor (x ∧ y) ≡ not x ∧ y
  step false false = refl
  step false true = refl
  step true false = refl
  step true true = refl

par-bit : ∀ x → par (bit x) ≡ x
par-bit false = refl
par-bit true = refl

parity-par : ∀ m → parity m ≡ bit (par m)
parity-par zero = refl
parity-par (suc zero) = refl
parity-par (suc (suc m)) = trans (parity-par m) (cong bit (sym (B.not-involutive (par m))))

delta-self : ∀ {m} (k : Fin m) → delta k k ≡ true
delta-self F.zero = refl
delta-self (F.suc k) = delta-self k

delta-other : ∀ {m} (k x : Fin m) → ¬ x ≡ k → delta k x ≡ false
delta-other F.zero F.zero ne with () ← ne refl
delta-other F.zero (F.suc x) ne = refl
delta-other (F.suc k) F.zero ne = refl
delta-other (F.suc k) (F.suc x) ne = delta-other k x (λ e → ne (cong F.suc e))

par-is : ∀ x k → par (is x k) ≡ delta k x
par-is x k with x ≟ k
... | yes refl = sym (delta-self k)
... | no ne = sym (delta-other k x ne)

-- Parity of a sum over Fin m (listed by `tabulate`) is the F₂ sum.
par-total : ∀ {m} (g : Fin n → ℕ) (h : Fin m → Fin n) → par (total g (tabulate h)) ≡ sum m (λ i → par (g (h i)))
par-total {zero} g h = refl
par-total {suc m} g h = trans (par-+ (g (h F.zero)) _) (cong (par (g (h F.zero)) xor_) (par-total g (λ i → h (F.suc i))))

weight-total : ∀ {m} (v : Fin n → Bool) (h : Fin m → Fin n) → total (λ k → bit (v k)) (tabulate h) ≡ weight (λ i → v (h i))
weight-total {zero} v h = refl
weight-total {suc m} v h = cong₂ _+_ (bit-if (v (h F.zero))) (weight-total v (λ i → h (F.suc i)))
  where
  bit-if : ∀ x → bit x ≡ (if x then 1 else 0)
  bit-if false = refl
  bit-if true = refl

module _ (a b : Fin n → Bool) (once : ∀ x → total (is x) (allFin n) ≡ 1) where

  coefficient : ∀ k → par (count a b once k) ≡ convolution _⊕_ a b k
  coefficient k = trans (par-total _ (λ i → i))
    (S.sum-cong n _ _ (λ i → trans (par-total _ (λ j → j)) (S.sum-cong n _ _ (λ j → term i j))))
    where
    term : ∀ i j → par (bit (a i) * bit (b j) * is (i ⊕ j) k) ≡ (delta k (i ⊕ j) ∧ (a i ∧ b j))
    term i j = trans (par-* (bit (a i) * bit (b j)) (is (i ⊕ j) k))
      (trans (cong₂ _∧_ (trans (par-* (bit (a i)) (bit (b j))) (cong₂ _∧_ (par-bit (a i)) (par-bit (b j)))) (par-is (i ⊕ j) k))
        (B.∧-comm (a i ∧ b j) (delta k (i ⊕ j))))

  product-convolution : product a b once ≡ weight (convolution _⊕_ a b)
  product-convolution = trans (total-cong (λ k → trans (parity-par (count a b once k)) (cong bit (coefficient k))) (allFin n))
    (weight-total (convolution _⊕_ a b) (λ i → i))
