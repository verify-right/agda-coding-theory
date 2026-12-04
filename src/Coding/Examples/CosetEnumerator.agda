{-# OPTIONS --safe --without-K #-}
-- Coset weight enumerators by evaluation: both sides of
-- `Coding.CosetEnumerator.coset-krawtchouk` computed independently.
module Coding.Examples.CosetEnumerator where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Fin.Base as F using (Fin)
open import Data.List.Base as List using (List; []; _∷_; length; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Coding.Binary using (Word; Matrix; dot; apply; tr)
open import Coding.Krawtchouk using (total; ε; krawtchouk)
open import Coding.CosetEnumerator using (fibre)
open import Probability.FixedWeight using (weight; zeros)

private
  t f : Bool
  t = true
  f = false

  word : (l : List Bool) → Word (length l)
  word l = List.lookup l

-- Σ_u (−1)^(u·y) K_w(|Aᵀu|; n).
spectral : ∀ {k n} → Matrix k n → Word k → ℕ → ℤ
spectral {k} A y w = total k (λ u → ε (dot u y) Data.Integer.Base.* krawtchouk (weight (apply (tr A) u)) (zeros (apply (tr A) u)) w)

-- Parity checks of the [7,4] Hamming code: column i is i + 1 in binary.
H : Matrix 3 7
H F.zero = word (t ∷ f ∷ t ∷ f ∷ t ∷ f ∷ t ∷ [])
H (F.suc F.zero) = word (f ∷ t ∷ t ∷ f ∷ f ∷ t ∷ t ∷ [])
H (F.suc (F.suc F.zero)) = word (f ∷ f ∷ f ∷ t ∷ t ∷ t ∷ t ∷ [])

-- Syndromes 0..7, bit r of y in coordinate r.
syndromes : List (Word 3)
syndromes =
    word (f ∷ f ∷ f ∷ []) ∷ word (t ∷ f ∷ f ∷ []) ∷ word (f ∷ t ∷ f ∷ []) ∷ word (t ∷ t ∷ f ∷ [])
  ∷ word (f ∷ f ∷ t ∷ []) ∷ word (t ∷ f ∷ t ∷ []) ∷ word (f ∷ t ∷ t ∷ []) ∷ word (t ∷ t ∷ t ∷ []) ∷ []

-- Weight 1: every nonzero syndrome has exactly one coset leader
-- (the code is perfect). Weight 3: 7 codewords; 4 words in every other coset.
hamming-1 : map (λ y → fibre H y 1) syndromes ≡ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []
hamming-1 = refl

hamming-3 : map (λ y → fibre H y 3) syndromes ≡ 7 ∷ 4 ∷ 4 ∷ 4 ∷ 4 ∷ 4 ∷ 4 ∷ 4 ∷ []
hamming-3 = refl

hamming-3-spectral : map (λ y → spectral H y 3) syndromes ≡ + 56 ∷ + 32 ∷ + 32 ∷ + 32 ∷ + 32 ∷ + 32 ∷ + 32 ∷ + 32 ∷ []
hamming-3-spectral = refl

-- Two rows of a circulant: the key x = 1101000 and its rotation by 2.
-- For r uniform of weight 3, (row₀·r, row₂·r) takes the values
-- 00, 10, 01, 11 with counts 8, 8, 8, 11 (out of C(7,3) = 35). The
-- spectral side depends only on |row₀| = |row₂| = 3 and |row₀ ⊕ row₂| = 4.
rows : Matrix 2 7
rows F.zero = word (t ∷ t ∷ f ∷ t ∷ f ∷ f ∷ f ∷ [])
rows (F.suc F.zero) = word (f ∷ f ∷ t ∷ t ∷ f ∷ t ∷ f ∷ [])

pairs : List (Word 2)
pairs = word (f ∷ f ∷ []) ∷ word (t ∷ f ∷ []) ∷ word (f ∷ t ∷ []) ∷ word (t ∷ t ∷ []) ∷ []

circulant-rows : map (λ y → fibre rows y 3) pairs ≡ 8 ∷ 8 ∷ 8 ∷ 11 ∷ []
circulant-rows = refl

circulant-rows-spectral : map (λ y → spectral rows y 3) pairs ≡ + 32 ∷ + 32 ∷ + 32 ∷ + 44 ∷ []
circulant-rows-spectral = refl
