{-# OPTIONS --safe --without-K #-}
-- Identify the fixed-weight character with the hypergeometric parity
-- bias used in the explicit monotonicity theorem.
-- Lemma 1 and Theorem 6 of https://eprint.iacr.org/2026/461.
module Coding.HypergeometricBias where

open import Coding.Binary using (Word)
open import Coding.Krawtchouk using (character; character-count)
open import Probability.FixedWeight using (weight; common; odd; count; vectors; choose; count-split; count-cong; fixed-weight-count)
open import Probability.WordMoments using (odd-overlap′)
open import Probability.ParityMonotone using (odd-terms)
open import Data.Nat.Base using (ℕ; _≡ᵇ_) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (_∧_; not)
import Data.Bool.Properties as B
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_)
import Data.Integer.Properties as Z
import Algebra.Bundles as Bundles
import Algebra.Properties.Group (Bundles.CommutativeRing.+-group Z.+-*-commutativeRing) as Add
open import Data.Integer.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂)

character-bias : ∀ {n} (y : Word n) k →
  character y k + (+ (odd-terms n (weight y) k) + + (odd-terms n (weight y) k)) ≡ + (choose n k)
character-bias {n} y k = trans (cong₂ _+_ (character-count y k) (cong₂ _+_ (cong +_ (sym odd-count)) (cong +_ (sym odd-count))))
  (trans (cancel ev od) (cong +_ partition))
  where
  selected = λ z → weight z ≡ᵇ k
  parity = λ z → odd (common y z)
  xs = vectors n
  ev = count (λ z → selected z ∧ not (parity z)) xs
  od = count (λ z → selected z ∧ parity z) xs
  odd-count : od ≡ odd-terms n (weight y) k
  odd-count = odd-overlap′ y k
  partition : ev +ℕ od ≡ choose n k
  partition = trans (N.+-comm ev od)
    (trans (cong₂ _+ℕ_
      (count-cong (λ z → B.∧-comm (selected z) (parity z)) xs)
      (count-cong (λ z → B.∧-comm (selected z) (not (parity z))) xs))
      (trans (sym (count-split parity selected xs)) (fixed-weight-count n k)))
  cancel : ∀ a b → (+ a - + b) + (+ b + + b) ≡ + a + + b
  cancel a b = solve 2 (λ a b → (a :- b) :+ (b :+ b) := a :+ b) refl (+ a) (+ b)
    where open +-*-Solver

open import Probability.ParityBias using (bias-num)
open import Data.Nat.Base using (_≤_) renaming (_*_ to _*ℕ_)

-- Truncated natural subtraction agrees with the signed character when
-- the odd-event count is at most half the shell size.
nonnegative-bias : ∀ {n} (y : Word n) k →
  2 *ℕ odd-terms n (weight y) k ≤ choose n k → character y k ≡ + (bias-num n (weight y) k)
nonnegative-bias {n} y k bound = Add.∙-cancelʳ (+ (o +ℕ o)) _ _
  (trans (character-bias y k) (sym right))
  where
  o = odd-terms n (weight y) k
  c = choose n k
  twice : 2 *ℕ o ≡ o +ℕ o
  twice = cong (o +ℕ_) (N.*-identityˡ o)
  right : + (bias-num n (weight y) k) + (+ o + + o) ≡ + c
  right = trans (cong (λ b → + (bias-num n (weight y) k) + + b) (sym twice))
    (cong +_ (N.m∸n+n≡m bound))
