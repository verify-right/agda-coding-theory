{-# OPTIONS --safe --without-K #-}
-- Exhaustive syndrome decoding. The first minimum in false-before-true
-- coordinate order resolves ties. Only syndromes in the image need leaders.
module Coding.SyndromeSearch where

open import Data.Bool.Base using (Bool; false; true)
import Data.Bool.Properties as B
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _+_; _<_)
import Data.Nat.Properties as N
import Data.Vec.Base as V
import Data.Vec.Properties as VP
open import Data.List.Base using (List; []; _∷_; filter)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.Any using (here)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; trans; sym)
open import Relation.Binary.Bundles using (TotalOrder)
import Data.List.Extrema as Extrema
open import Coding.Binary using (Word; Matrix; _≐_; _⊞_; apply; apply-cong; Kernel; syndrome-add; syndrome-coset)
import Coding.SyndromeLeader as SL
import Coding.BinaryDistance as HD
import Coding.WeightLex as Lex

Bits = V.Vec Bool

open import Probability.Finite using (Finite; vectors≡; bool)

words : ∀ n → List (Bits n)
words n = Finite.elements (vectors≡ bool n)

listed : ∀ {n} (x : Bits n) → x ∈ words n
listed {n} = Finite.listed (vectors≡ bool n)

import Relation.Nullary.Decidable
-- Construct a witness of a decidable predicate on finite binary words.
-- Respect for pointwise equality permits normalization through tabulate.
exists? : ∀ {n} (P : Word n → Set) →
  (∀ {a b} → a ≐ b → P a → P b) → (∀ a → Relation.Nullary.Decidable.Dec (P a)) →
  Relation.Nullary.Decidable.Dec (Data.Product.Base.Σ (Word n) P)
exists? {n} P resp dec with Data.List.Relation.Unary.Any.any? (λ a → dec (V.lookup a)) (words n)
... | Relation.Nullary.Decidable.yes hit with Data.List.Relation.Unary.Any.satisfied hit
...   | a , pa = Relation.Nullary.Decidable.yes (V.lookup a , pa)
exists? {n} P resp dec | Relation.Nullary.Decidable.no absent = Relation.Nullary.Decidable.no
  (λ { (a , pa) → absent (Data.List.Membership.Propositional.lose (listed (V.tabulate a))
    (resp (λ i → sym (VP.lookup∘tabulate a i)) pa)) })

module Table {m n} (H : Matrix m n) where
  syndrome : Bits n → Bits m
  syndrome x = V.tabulate (apply H (V.lookup x))

  matches = λ (s : Bits m) (x : Bits n) → VP.≡-dec B._≟_ (syndrome x) s

  fibre : Bits m → List (Bits n)
  fibre s = filter (matches s) (words n)

  sound : ∀ s {x} → x ∈ fibre s → syndrome x ≡ s
  sound s h = proj₂ (∈-filter⁻ (matches s) {xs = words n} h)

  complete : ∀ {s} x → syndrome x ≡ s → x ∈ fibre s
  complete {s} x = ∈-filter⁺ (matches s) (listed x)

  module Optimum {a b c} (O : TotalOrder a b c) (score : Bits n → TotalOrder.Carrier O) where
    open TotalOrder O using () renaming (_≤_ to _≼_)
    open Extrema O

    select : List (Bits n) → Bits n
    select [] = V.replicate n false
    select (x ∷ xs) = argmin score x (x ∷ xs)

    selected : ∀ {x} xs → x ∈ xs → select xs ∈ xs
    selected (y ∷ ys) h with argmin-sel score y (y ∷ ys)
    ... | inj₁ eq = here eq
    ... | inj₂ mem = mem

    best : ∀ {x} xs → x ∈ xs → score (select xs) ≼ score x
    best {x} (y ∷ ys) h = f[argmin]≤v⁺ {f = score} y (y ∷ ys)
      (inj₂ (Data.List.Membership.Propositional.lose h (TotalOrder.refl O)))

    leader : Bits m → Bits n
    leader s = select (fibre s)

    represents : ∀ {s} x → syndrome x ≡ s → syndrome (leader s) ≡ s
    represents {s} x hx = sound s (selected (fibre s) (complete x hx))

    optimal : ∀ {s} x → syndrome x ≡ s → score (leader s) ≼ score x
    optimal {s} x hx = best (fibre s) (complete x hx)

    wordLeader : Word m → Word n
    wordLeader s = V.lookup (leader (V.tabulate s))

    module D = SL.Decoder H wordLeader (λ h i → cong (λ s → V.lookup (leader s) i) (VP.tabulate-cong h))

    image : ∀ y → syndrome (V.tabulate y) ≡ V.tabulate (apply H y)
    image y = VP.tabulate-cong (apply-cong H _ y (VP.lookup∘tabulate y))

    section : ∀ y → apply H (wordLeader (apply H y)) ≐ apply H y
    section y i = trans (sym (VP.lookup∘tabulate _ i))
      (trans (cong (λ s → V.lookup s i) (represents (V.tabulate y) (image y))) (VP.lookup∘tabulate _ i))

    codeword : ∀ y → Kernel H (D.decode y)
    codeword y i = trans (syndrome-add H y _ i)
      (trans (cong (apply H y i Coding.Binary.xor_) (section y i)) (B.xor-same (apply H y i)))

    residual : ∀ y → (y ⊞ D.decode y) ≐ wordLeader (apply H y)
    residual y i with y i | wordLeader (apply H y) i
    ... | false | false = refl
    ... | false | true = refl
    ... | true | false = refl
    ... | true | true = refl

  module Minimum where
    module Ranked = Optimum Lex.order Lex.rank
    open Ranked public hiding (optimal)
    optimal : ∀ {s} x → syndrome x ≡ s → HD.weight false (leader s) ≤ HD.weight false x
    optimal x eq = Lex.weight-order (Ranked.optimal x eq)
  open Minimum using (wordLeader; module D; image; optimal; residual)

  nearest : ∀ y c → Kernel H c →
    HD.distance (V.tabulate y) (V.tabulate (D.decode y)) ≤ HD.distance (V.tabulate y) (V.tabulate c)
  nearest y c hc = subst₂ _≤_ left (HD.word-weight y c)
    (optimal (V.tabulate (y ⊞ c)) (trans (image (y ⊞ c)) (VP.tabulate-cong (syndrome-coset H y c hc))))
    where
    open import Relation.Binary.PropositionalEquality using (subst₂)
    left = trans (cong (HD.weight false) (sym (VP.tabulate∘lookup (Minimum.leader (V.tabulate (apply H y))))))
      (trans (cong (HD.weight false) (sym (VP.tabulate-cong (residual y)))) (HD.word-weight y (D.decode y)))

  radius : ∀ d (far : ∀ a b → Kernel H a → Kernel H b →
                  HD.distance (V.tabulate a) (V.tabulate b) < d → a ≐ b)
    y c → Kernel H c → let r = HD.distance (V.tabulate y) (V.tabulate c) in
    r + r < d → D.decode y ≐ c
  radius d far y c hc within = far _ c (Minimum.codeword y) hc
    (N.≤-<-trans (N.≤-trans (HD.triangle _ _ (V.tabulate y)) (N.+-monoˡ-≤ _ (nearest y c hc))) within)

module Example where
  import Data.Fin.Base as F
  H : Matrix 1 2
  H _ _ = true
  open Table H

  -- Both single errors have odd parity. Coordinate zero is compared first.
  odd-leader : Minimum.leader (true V.∷ V.[]) ≡ false V.∷ true V.∷ V.[]
  odd-leader = refl
