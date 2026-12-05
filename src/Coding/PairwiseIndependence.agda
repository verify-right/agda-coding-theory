{-# OPTIONS --safe --without-K #-}
-- A uniformly random linear functional g ∈ 𝔽₂ⁿ is pairwise independent on
-- distinct nonzero inputs.
--
-- For nonzero x ≠ y (so x, y and x ⊕ y are nonzero) and any α, β:
--   Σ_g (1 + (−1)^(g·x ⊕ α))(1 + (−1)^(g·y ⊕ β)) = 2ⁿ        (`pairwise`),
-- and the summand is 4·[g·x = α]·[g·y = β] (`indicator`); hence
--   #{g : g·x = α, g·y = β} = 2ⁿ⁻²,
-- so (g·x, g·y) is uniform on 𝔽₂². Row by row this gives the second
-- moments of a uniformly random linear map G : 𝔽₂ⁿ → 𝔽₂ᵏ: (Gx, Gy) is
-- uniform on 𝔽₂ᵏ × 𝔽₂ᵏ (Doron et al., "Discrepancy for random linear
-- codes", arXiv:2606.24471, the second-moment step of Lemma 4.4, q = 2).
-- Proof: expand the product; each nonconstant term is a character sum
-- Σ_g (−1)^(g·v) with v ∈ {x, y, x ⊕ y} nonzero, which vanishes
-- (`Coding.CosetEnumerator.orthogonality`).
module Coding.PairwiseIndependence where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_)
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; 1ℤ; _+_; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Coding.Binary using (Word; dot; dot-add; _⊞_; _xor_)
open import Coding.Krawtchouk using (total; total-cong; total-scale; ε; ε-xor)
open import Coding.CosetEnumerator using (null; orthogonality; total-add)

total-one : ∀ n → total n (λ _ → 1ℤ) ≡ + (2 ^ n)
total-one zero = refl
total-one (suc n) = trans (cong₂ _+_ (total-one n) (total-one n)) (ZP.pos-+ (2 ^ n) (2 ^ n) ⟨ trans ⟩ cong +_ (sym (ℕ-double (2 ^ n))))
  where
  open import Function.Base using (_⟨_⟩_)
  ℕ-double : ∀ m → 2 ℕ.* m ≡ m ℕ.+ m
  ℕ-double m = cong (m ℕ.+_) (Data.Nat.Properties.+-identityʳ m)
    where import Data.Nat.Properties

vanish : ∀ n (v : Word n) → null v ≡ false → total n (λ g → ε (dot g v)) ≡ 0ℤ
vanish n v nz = trans (orthogonality n v) (cong (λ b → Data.Bool.Base.if b then + (2 ^ n) else 0ℤ) nz)
  where import Data.Bool.Base

indicator : ∀ a b → (1ℤ + ε a) * (1ℤ + ε b) ≡ (Data.Bool.Base.if a then 0ℤ else Data.Bool.Base.if b then 0ℤ else + 4)
indicator false false = refl
indicator false true = refl
indicator true false = refl
indicator true true = refl
  where import Data.Bool.Base

private
  expand : ∀ s t a b → (1ℤ + a * s) * (1ℤ + b * t) ≡ ((1ℤ + a * s) + b * t) + a * b * (s * t)
  expand = solve-∀

  per : ∀ {n} (x y g : Word n) α β →
    (1ℤ + ε (dot g x xor α)) * (1ℤ + ε (dot g y xor β))
      ≡ ((1ℤ + ε α * ε (dot g x)) + ε β * ε (dot g y)) + ε α * ε β * ε (dot g (x ⊞ y))
  per x y g α β =
    trans (cong₂ (λ s t → (1ℤ + s) * (1ℤ + t))
            (trans (ε-xor (dot g x) α) (ZP.*-comm (ε (dot g x)) (ε α)))
            (trans (ε-xor (dot g y) β) (ZP.*-comm (ε (dot g y)) (ε β))))
      (trans (expand (ε (dot g x)) (ε (dot g y)) (ε α) (ε β))
        (cong (λ z → ((1ℤ + ε α * ε (dot g x)) + ε β * ε (dot g y)) + ε α * ε β * z)
          (trans (sym (ε-xor (dot g x) (dot g y))) (cong ε (sym (dot-add g x y))))))

pairwise : ∀ n (x y : Word n) α β → null x ≡ false → null y ≡ false → null (x ⊞ y) ≡ false →
  total n (λ g → (1ℤ + ε (dot g x xor α)) * (1ℤ + ε (dot g y xor β))) ≡ + (2 ^ n)
pairwise n x y α β nx ny nxy =
  trans (total-cong n (λ g → per x y g α β))
  (trans (total-add n _ _)
  (trans (cong₂ _+_ (trans (total-add n _ _) (cong₂ _+_ (total-add n _ _) refl)) refl)
  (trans (cong₂ _+_ (cong₂ _+_ (cong₂ _+_ (total-one n) (trans (total-scale n (ε α) _) (cong (ε α *_) (vanish n x nx))))
                                 (trans (total-scale n (ε β) _) (cong (ε β *_) (vanish n y ny))))
                     (trans (total-scale n (ε α * ε β) _) (cong (ε α * ε β *_) (vanish n (x ⊞ y) nxy))))
    (tidy (+ (2 ^ n)) (ε α) (ε β)))))
  where
  tidy : ∀ t a b → ((t + a * 0ℤ) + b * 0ℤ) + a * b * 0ℤ ≡ t
  tidy = solve-∀
