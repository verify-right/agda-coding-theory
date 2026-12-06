{-# OPTIONS --safe --without-K #-}
-- A received word y contributes mass(y + c) to the joint success count
-- if the decoder returns c. Summing over y counts every successful pair
-- once: its sent word is c and its error is uniquely y + c.
open import Data.Nat.Base using (ℕ)
open import Coding.Binary using (Matrix)
module Coding.AdditiveLikelihood {m n} (H : Matrix m n) where

open import Coding.Binary using (Word; Kernel; _≐_; _⊞_; apply; syndrome-coset)
open import Coding.SyndromeSearch using (Bits; words; module Table)
open Table H
import Data.Vec.Base as V
import Data.Vec.Properties as VP
import Relation.Binary.Construct.Flip.Ord as Flip
import Data.Nat.Properties as N
open import Data.Nat.Base using (_≤_)
open import Probability.FixedWeight using (total; total-cong)
open import Probability.Finite using (total-mono)
open import Data.Bool.Base using (false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

module Channel (mass : Bits n → ℕ) where
  module ML = Optimum (Flip.totalOrder N.≤-totalOrder) mass

  likelihood : Word n → Word n → ℕ
  likelihood y c = mass (V.tabulate (y ⊞ c))

  most-likely : ∀ y c → Kernel H c → likelihood y c ≤ likelihood y (ML.D.decode y)
  most-likely y c hc = subst (likelihood y c ≤_) (sym cost)
    (ML.optimal (V.tabulate (y ⊞ c)) (trans (ML.image (y ⊞ c)) (VP.tabulate-cong (syndrome-coset H y c hc))))
    where
    cost = cong mass (trans (VP.tabulate-cong (ML.residual y)) (VP.tabulate∘lookup _))

  -- For a uniform transmitted codeword the common denominator is the
  -- number of codewords times the total noise mass, assumed positive.
  joint-success : (Word n → Word n) → ℕ
  joint-success f = total (λ v → likelihood (V.lookup v) (f (V.lookup v))) (words n)

  average-optimal : ∀ f → (∀ y → Kernel H (f y)) → joint-success f ≤ joint-success ML.D.decode
  average-optimal f valid = total-mono (λ v → most-likely (V.lookup v) _ (valid _)) (words n)

module CommonNoise (leader : Word m → Word n)
  (resp : ∀ {s t} → s ≐ t → leader s ≐ leader t) (mass : Bits n → ℕ) where
  open import Coding.SyndromeLeader using (module Decoder)
  module D = Decoder H leader resp
  import Data.Bool.Properties as B
  open import Relation.Nullary.Decidable using (yes; no)
  open import Data.Empty using (⊥-elim)

  contribution : Bits n → Word n → ℕ
  contribution v c with VP.≡-dec B._≟_ (V.tabulate (D.decode (V.lookup v ⊞ c))) (V.tabulate c)
  ... | yes _ = mass v
  ... | no _ = 0

  fixed-success : Word n → ℕ
  fixed-success c = total (λ v → contribution v c) (words n)

  same-success : ∀ c b → Kernel H c → Kernel H b → fixed-success c ≡ fixed-success b
  same-success c b hc hb = total-cong point (words n)
    where
    success : ∀ v c b → Kernel H c → Kernel H b →
      V.tabulate (D.decode (V.lookup v ⊞ c)) ≡ V.tabulate c →
      V.tabulate (D.decode (V.lookup v ⊞ b)) ≡ V.tabulate b
    success v c b hc hb eq = VP.tabulate-cong (D.zero→success (V.lookup v) b hb
      (D.success→zero (V.lookup v) c hc (λ i → trans (sym (VP.lookup∘tabulate (D.decode (V.lookup v ⊞ c)) i)) (trans (cong (λ z → V.lookup z i) eq) (VP.lookup∘tabulate _ i)))))

    point : ∀ v → contribution v c ≡ contribution v b
    point v with VP.≡-dec B._≟_ (V.tabulate (D.decode (V.lookup v ⊞ c))) (V.tabulate c)
               | VP.≡-dec B._≟_ (V.tabulate (D.decode (V.lookup v ⊞ b))) (V.tabulate b)
    ... | yes _ | yes _ = refl
    ... | no _  | no _  = refl
    ... | yes h | no k = ⊥-elim (k (success v c b hc hb h))
    ... | no k | yes h = ⊥-elim (k (success v b c hb hc h))
