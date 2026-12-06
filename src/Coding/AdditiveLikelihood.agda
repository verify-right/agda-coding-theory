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

open import Relation.Binary.Bundles using (TotalOrder)

-- Comparing masses chooses a maximum in each finite fibre. Monotonicity
-- of the finite sum then suffices for optimal uniform-message success.
module OrderedChannel {a b c} (O : TotalOrder a b c) (mass : Bits n → TotalOrder.Carrier O) where
  open TotalOrder O using (Carrier) renaming (_≤_ to _≼_)
  module ML = Optimum (Flip.totalOrder O) mass

  likelihood : Word n → Word n → Carrier
  likelihood y c = mass (V.tabulate (y ⊞ c))

  most-likely : ∀ y c → Kernel H c → likelihood y c ≼ likelihood y (ML.D.decode y)
  most-likely y c hc = subst (likelihood y c ≼_) (sym cost)
    (ML.optimal (V.tabulate (y ⊞ c)) (trans (ML.image (y ⊞ c)) (VP.tabulate-cong (syndrome-coset H y c hc))))
    where
    cost = cong mass (trans (VP.tabulate-cong (ML.residual y)) (VP.tabulate∘lookup _))

  module Sum (sum : (Bits n → Carrier) → Carrier)
             (mono : ∀ {f g} → (∀ v → f v ≼ g v) → sum f ≼ sum g) where
    joint-success : (Word n → Word n) → Carrier
    joint-success f = sum (λ v → likelihood (V.lookup v) (f (V.lookup v)))

    average-optimal : ∀ f → (∀ y → Kernel H (f y)) → joint-success f ≼ joint-success ML.D.decode
    average-optimal f valid = mono (λ v → most-likely (V.lookup v) _ (valid _))

-- A common denominator represents any finite rational noise law.
-- Normalization divides both success counts by |ker H| times its mass.
module Channel (mass : Bits n → ℕ) where
  open OrderedChannel N.≤-totalOrder mass public
  open Sum (λ f → total f (words n)) (λ p → total-mono p (words n)) public

  module Pairs (decoder : Word n → Word n) where
    private
      open import Probability.Finite using (Finite; vectors≡; bool; total-swap; module Map)
      open import Relation.Nullary.Decidable using (does)
      open import Data.Bool.Base using (if_then_else_; _xor_; true)
      import Data.Bool.Properties as B
      F = vectors≡ bool n
      module W = Finite F

      out : Bits n → Bits n
      out y = V.tabulate (decoder (V.lookup y))

      shift : Bits n → Bits n → Bits n
      shift c y = V.tabulate (V.lookup y ⊞ V.lookup c)

      cancel : ∀ (c y : Bits n) → shift c (shift c y) ≡ y
      cancel c y = trans (VP.tabulate-cong point) (VP.tabulate∘lookup y)
        where
        bit-cancel : ∀ a b → (a xor b) xor b ≡ a
        bit-cancel a b = trans (B.xor-assoc a b b)
          (trans (cong (a xor_) (B.xor-same b)) (B.xor-identityʳ a))
        point = λ i → trans (cong (_xor V.lookup c i) (VP.lookup∘tabulate (V.lookup y ⊞ V.lookup c) i))
                            (bit-cancel (V.lookup y i) (V.lookup c i))

      received : Bits n → Bits n → ℕ
      received y c = if does (out y W.≟ c) then mass (shift c y) else 0

      row : ∀ y → W.sum (received y) ≡ likelihood (V.lookup y) (decoder (V.lookup y))
      row y = trans (W.pick (λ c → mass (shift c y)) (cong _) (out y))
        (cong mass (VP.tabulate-cong (λ i → cong (V.lookup y i xor_) (VP.lookup∘tabulate (decoder (V.lookup y)) i))))

    -- For each possible sent word, sum the masses of exactly the errors
    -- on which the decoder returns it. A codeword-valued decoder makes
    -- every non-codeword row zero.
    success : Bits n → Bits n → ℕ
    success c e = if does (out (shift c e) W.≟ c) then mass e else 0

    by-message : ℕ
    by-message = W.sum (λ c → W.sum (success c))

    reindex : by-message ≡ joint-success decoder
    reindex = trans (W.sum-cong column)
      (trans (total-swap (λ c y → received y c) (words n) (words n)) (W.sum-cong row))
      where
      column : ∀ c → W.sum (success c) ≡ W.sum (λ y → received y c)
      column c = trans (W.sum-cong point) (I.preserves refl (λ y → received y c) (cong _))
        where
        inj : ∀ {y z} → shift c y ≡ shift c z → y ≡ z
        inj {y} {z} eq = trans (sym (cancel c y)) (trans (cong (shift c) eq) (cancel c z))
        module I = Map.Injective F F (shift c) (cong (shift c)) inj
        point : ∀ e → success c e ≡ received (shift c e) c
        point e with does (out (shift c e) W.≟ c)
        ... | true = cong mass (sym (cancel c e))
        ... | false = refl

  uniform-message-optimal : ∀ f → (∀ y → Kernel H (f y)) → Pairs.by-message f ≤ Pairs.by-message ML.D.decode
  uniform-message-optimal f valid = Relation.Binary.PropositionalEquality.subst₂ _≤_
    (sym (Pairs.reindex f)) (sym (Pairs.reindex ML.D.decode)) (average-optimal f valid)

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
