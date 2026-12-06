{-# OPTIONS --safe --without-K #-}
-- Joint characters and exact laws of sums of independent linear images of
-- fixed-weight sources.
--
-- A source list S = ((n₁, A₁, k₁), …, (n_r, A_r, k_r)) describes
--   Y = c ⊕ A₁X₁ ⊕ … ⊕ A_rX_r  in 𝔽₂ᵐ,
-- with X_a uniform on the weight-k_a words of 𝔽₂^(n_a), independent, and
-- A_a : 𝔽₂^(n_a) → 𝔽₂ᵐ linear. Selecting or truncating output coordinates
-- is a further linear map, so it is absorbed into the A_a.
--
-- Character law (`product-law`): for every mask M ∈ 𝔽₂ᵐ,
--   Σ_{x₁,…,x_r} (−1)^(M·Y) = (−1)^(M·c) · Π_a K_{k_a}(|A_aᵀM|; n_a),
-- where K is the Krawtchouk coefficient of `Coding.Krawtchouk`. Dividing
-- by Π_a C(n_a, k_a) gives E[(−1)^(M·Y)] = (−1)^(M·c)·Π_a B_a(|A_aᵀM|)
-- with the normalized character B_a(j) = K_{k_a}(j; n_a)/C(n_a, k_a).
-- This generalizes `Coding.LinearCharacter.linear₂` and `linear₃`.
--
-- Walsh inversion (`inversion`, `walsh`): with
-- N(S, c, y) = #{(x₁,…,x_r) : |x_a| = k_a, Y = y} (`fibre`),
--   2ᵐ · N(S, c, y) = Σ_{u ∈ 𝔽₂ᵐ} (−1)^(u·(c ⊕ y)) · Π_a K_{k_a}(|A_aᵀu|; n_a).
-- For one source and c = 0 this is `Coding.CosetEnumerator.coset-krawtchouk`.
-- Joint inclusion probabilities of output coordinates are sums of N over
-- the words y that contain them, so they follow by summing this formula.
--
-- No independence of output bits is assumed: the only independence is
-- between the sources, and it enters through the iterated sum.
-- Reference: MacWilliams and Sloane, The Theory of Error-Correcting Codes
-- (1977), Ch. 5, §2 (Fourier transform on 𝔽₂ᵐ) and §7 (Krawtchouk
-- polynomials).
module Coding.SourceCharacters where

open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.Nat.Base as ℕ using (ℕ; _≡ᵇ_; _^_)
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; 1ℤ; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)
open import Coding.Binary using (Word; Matrix; dot; apply; tr; _⊞_; dot-add)
open import Coding.Krawtchouk using (total; total-cong; total-scale; ε; ε-xor; scale-if; krawtchouk)
open import Coding.CosetEnumerator using (null; total-swap; total-if; orthogonality)
open import Probability.FixedWeight using (weight; zeros)
import Coding.LinearCharacter as LC

-- Independent sources (n, A, k) mapping into 𝔽₂ᵐ.
data Sources (m : ℕ) : Set where
  []     : Sources m
  source : (n : ℕ) → Matrix m n → ℕ → Sources m → Sources m

-- Σ over all source tuples of weights k_a, of f(c ⊕ Σ A_a x_a).
sum : ∀ {m} → Sources m → (Word m → ℤ) → Word m → ℤ
sum [] f c = f c
sum (source n A k S) f c = total n (λ x → if weight x ≡ᵇ k then sum S f (c ⊞ apply A x) else 0ℤ)

-- Π_a K_{k_a}(|A_aᵀM|; n_a).
kernel : ∀ {m n} → Word m → Matrix m n → ℕ → ℤ
kernel M A k = krawtchouk (weight (apply (tr A) M)) (zeros (apply (tr A) M)) k

product : ∀ {m} → Sources m → Word m → ℤ
product [] M = 1ℤ
product (source n A k S) M = kernel M A k * product S M

-- Signed count Σ (−1)^(M·Y), and the joint fibre N(S, c, y).
signed : ∀ {m} → Sources m → Word m → Word m → ℤ
signed S c M = sum S (λ z → ε (dot M z)) c

fibre : ∀ {m} → Sources m → Word m → Word m → ℤ
fibre S c y = sum S (λ z → if null (z ⊞ y) then 1ℤ else 0ℤ) c

-- The character law.
product-law : ∀ {m} (S : Sources m) c M → signed S c M ≡ ε (dot M c) * product S M
product-law [] c M = sym (ZP.*-identityʳ _)
product-law (source n A k S) c M =
  trans (total-cong n pt)
    (trans (total-scale n P _)
      (trans (cong (P *_) (LC.linear A c M k)) (rearrange P (ε (dot M c)) (kernel M A k))))
  where
  P = product S M
  pt : ∀ x → (if weight x ≡ᵇ k then signed S (c ⊞ apply A x) M else 0ℤ)
           ≡ P * (if weight x ≡ᵇ k then ε (dot M (c ⊞ apply A x)) else 0ℤ)
  pt x = trans (cong (λ t → if weight x ≡ᵇ k then t else 0ℤ)
                 (trans (product-law S (c ⊞ apply A x) M) (ZP.*-comm _ P)))
           (scale-if P (weight x ≡ᵇ k) _)
  rearrange : ∀ p e q → p * (e * q) ≡ e * (q * p)
  rearrange = solve-∀

-- Walsh inversion of the joint fibre.
inversion : ∀ {m} (S : Sources m) c y →
  + (2 ^ m) * fibre S c y ≡ total m (λ u → ε (dot u y) * signed S c u)
inversion {m} [] c y = sym
  (trans (total-cong m (λ u → trans (sym (ε-xor (dot u y) (dot u c))) (cong ε (sym (dot-add u y c)))))
    (trans (orthogonality m (y ⊞ c)) (indicator (null (y ⊞ c)) (null (c ⊞ y)) (null-comm y c))))
  where
  null-comm : ∀ (a b : Word m) → null (a ⊞ b) ≡ null (b ⊞ a)
  null-comm a b = cong (_≡ᵇ 0) (Probability.FixedWeight.weight-cong {u = a ⊞ b} {v = b ⊞ a} (λ i → Data.Bool.Properties.xor-comm (a i) (b i)))
    where import Probability.FixedWeight; import Data.Bool.Properties
  indicator : ∀ p q → p ≡ q → (if p then + (2 ^ m) else 0ℤ) ≡ + (2 ^ m) * (if q then 1ℤ else 0ℤ)
  indicator false .false refl = sym (ZP.*-zeroʳ (+ (2 ^ m)))
  indicator true .true refl = sym (ZP.*-identityʳ (+ (2 ^ m)))
inversion {m} (source n A k S) c y = sym
  (trans (total-cong m (λ u → trans (sym (total-scale n (ε (dot u y)) _))
                                   (total-cong n (λ x → sym (scale-if (ε (dot u y)) (weight x ≡ᵇ k) _)))))
  (trans (total-swap m n _)
  (trans (total-cong n (λ x → trans (total-if m (weight x ≡ᵇ k) _)
                                   (trans (cong (λ t → if weight x ≡ᵇ k then t else 0ℤ) (sym (inversion S (c ⊞ apply A x) y)))
                                          (scale-if (+ (2 ^ m)) (weight x ≡ᵇ k) _))))
         (total-scale n (+ (2 ^ m)) _))))

-- Inversion in closed form: only Krawtchouk values appear.
walsh : ∀ {m} (S : Sources m) c y →
  + (2 ^ m) * fibre S c y ≡ total m (λ u → ε (dot u (c ⊞ y)) * product S u)
walsh {m} S c y = trans (inversion S c y) (total-cong m (λ u →
  trans (cong (ε (dot u y) *_) (product-law S c u))
    (trans (sym (ZP.*-assoc (ε (dot u y)) (ε (dot u c)) (product S u)))
      (cong (_* product S u) (trans (sym (ε-xor (dot u y) (dot u c)))
        (cong ε (trans (Data.Bool.Properties.xor-comm (dot u y) (dot u c)) (sym (dot-add u c y)))))))))
  where import Data.Bool.Properties

------------------------------------------------------------------------
-- Example: m = 4, sources (shift, weight 1) and (identity, weight 1),
-- c = 0, y = 1100. The pairs (x₁, x₂) with shift·x₁ ⊕ x₂ = 1100 are
-- x₁ = e₁, x₂ = e₀ and x₁ = e₂, x₂ = e₁ (x ↦ shift·x moves e_{i+1} to e_i),
-- so N = 2, and the Krawtchouk side gives 16·2 = 32.

private
  module Example where
    open import Data.Fin.Base using (Fin; zero; suc)
    open import Data.Fin.Properties using (_≟_)
    open import Relation.Nullary.Decidable using (does)

    next : Fin 4 → Fin 4
    next zero = suc zero
    next (suc zero) = suc (suc zero)
    next (suc (suc zero)) = suc (suc (suc zero))
    next (suc (suc (suc zero))) = zero

    shift identity : Matrix 4 4
    shift i j = does (j ≟ next i)
    identity i j = does (j ≟ i)

    S : Sources 4
    S = source 4 shift 1 (source 4 identity 1 [])

    y : Word 4
    y zero = true
    y (suc zero) = true
    y _ = false

    direct : fibre S (λ _ → false) y ≡ + 2
    direct = refl

    fourier : total 4 (λ u → ε (dot u ((λ _ → false) ⊞ y)) * product S u) ≡ + 32
    fourier = refl
