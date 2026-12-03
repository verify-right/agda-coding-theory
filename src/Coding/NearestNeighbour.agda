{-# OPTIONS --safe --without-K #-}
-- When does a competing codeword beat the transmitted one? Let c₀ be sent,
-- e the error, y = c₀ ⊕ e the received word, c₁ a competitor and
-- c = c₀ ⊕ c₁. Coordinatewise counting gives
--
--   d(y, c₁) + 2|e ∧ c| = d(y, c₀) + |c|          (`competitor-distance`)
--
-- so c₁ is at least as close as c₀ iff 2|e ∧ c| ≥ |c| (`at-least-as-close`),
-- and strictly closer iff 2|e ∧ c| > |c| (`strictly-closer`). Ties are the
-- case 2|e ∧ c| = |c|. No linearity of the code is used.
module Coding.NearestNeighbour where

open import Data.Bool.Base using (Bool; true; false; _xor_; _∧_)
open import Data.Bool.Properties using (_≟_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Vec.Base using (Vec; []; _∷_; zipWith)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂; trans; sym; subst)
open import Coding.HammingDistance _≟_ public using (distance; weight)

-- |e ∧ c|, the size of the intersection of the supports.
meet : ∀ {n} → Vec Bool n → Vec Bool n → ℕ
meet e c = weight false (zipWith _∧_ e c)

private
  -- One coordinate with d(y,c₁)-, meet- and d(y,c₀)-, |c|-contributions
  -- m₁, k, m₀, f satisfying m₁ + 2k = m₀ + f.
  step : ∀ m₁ k m₀ f {D₁ M D₀ W} → m₁ + 2 * k ≡ m₀ + f → D₁ + 2 * M ≡ D₀ + W →
    (m₁ + D₁) + 2 * (k + M) ≡ (m₀ + D₀) + (f + W)
  step m₁ k m₀ f {D₁} {M} {D₀} {W} e ih = trans (regroup m₁ k D₁ M) (trans (cong₂ _+_ e ih) (regroup′ m₀ f D₀ W))
    where
    regroup : ∀ a b A B → (a + A) + 2 * (b + B) ≡ (a + 2 * b) + (A + 2 * B)
    regroup = solve-∀
    regroup′ : ∀ a b A B → (a + b) + (A + B) ≡ (a + A) + (b + B)
    regroup′ = solve-∀

competitor-distance : ∀ {n} (c₀ c₁ e : Vec Bool n) →
  let y = zipWith _xor_ c₀ e ; c = zipWith _xor_ c₀ c₁
  in distance y c₁ + 2 * meet e c ≡ distance y c₀ + weight false c

private
  next : ∀ m₁ k m₀ f → m₁ + 2 * k ≡ m₀ + f → ∀ {n} (c₀ c₁ e : Vec Bool n) →
    (m₁ + distance (zipWith _xor_ c₀ e) c₁) + 2 * (k + meet e (zipWith _xor_ c₀ c₁))
      ≡ (m₀ + distance (zipWith _xor_ c₀ e) c₀) + (f + weight false (zipWith _xor_ c₀ c₁))
  next m₁ k m₀ f eq c₀ c₁ e = step m₁ k m₀ f eq (competitor-distance c₀ c₁ e)

competitor-distance [] [] [] = refl
competitor-distance (false ∷ c₀) (false ∷ c₁) (false ∷ e) = next 0 0 0 0 refl c₀ c₁ e
competitor-distance (false ∷ c₀) (false ∷ c₁) (true ∷ e) = next 1 0 1 0 refl c₀ c₁ e
competitor-distance (false ∷ c₀) (true ∷ c₁) (false ∷ e) = next 1 0 0 1 refl c₀ c₁ e
competitor-distance (false ∷ c₀) (true ∷ c₁) (true ∷ e) = next 0 1 1 1 refl c₀ c₁ e
competitor-distance (true ∷ c₀) (false ∷ c₁) (false ∷ e) = next 1 0 0 1 refl c₀ c₁ e
competitor-distance (true ∷ c₀) (false ∷ c₁) (true ∷ e) = next 0 1 1 1 refl c₀ c₁ e
competitor-distance (true ∷ c₀) (true ∷ c₁) (false ∷ e) = next 0 0 0 0 refl c₀ c₁ e
competitor-distance (true ∷ c₀) (true ∷ c₁) (true ∷ e) = next 1 0 1 0 refl c₀ c₁ e

module _ {n} (c₀ c₁ e : Vec Bool n) where
  private
    y = zipWith _xor_ c₀ e
    c = zipWith _xor_ c₀ c₁
    identity = competitor-distance c₀ c₁ e

  -- c₁ is at least as close as c₀ iff |c| ≤ 2|e ∧ c| (ties included).
  at-least-as-close : distance y c₁ ≤ distance y c₀ → weight false c ≤ 2 * meet e c
  at-least-as-close close = NP.+-cancelˡ-≤ (distance y c₀) _ _
    (subst (_≤ distance y c₀ + 2 * meet e c) identity (NP.+-monoˡ-≤ (2 * meet e c) close))

  as-close-if : weight false c ≤ 2 * meet e c → distance y c₁ ≤ distance y c₀
  as-close-if heavy = NP.+-cancelʳ-≤ (2 * meet e c) _ _
    (subst (_≤ distance y c₀ + 2 * meet e c) (sym identity) (NP.+-monoʳ-≤ (distance y c₀) heavy))

  -- c₀ is strictly closer iff 2|e ∧ c| < |c|.
  strictly-closer : 2 * meet e c < weight false c → distance y c₀ < distance y c₁
  strictly-closer light = NP.≰⇒> (λ le → NP.<⇒≱ light (at-least-as-close le))

  strictly-closer-only-if : distance y c₀ < distance y c₁ → 2 * meet e c < weight false c
  strictly-closer-only-if far = NP.≰⇒> (λ le → NP.<⇒≱ far (as-close-if le))
