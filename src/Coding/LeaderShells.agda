{-# OPTIONS --safe --without-K #-}
-- Incidence form of monotonicity on uniform weight shells. For a fixed
-- parity-check matrix, choose z,o with n = z + o + 1. Dividing by the
-- number of edges between these two shells yields the fraction inequality.
open import Data.Nat.Base using (ℕ)
open import Coding.Binary using (Matrix)
module Coding.LeaderShells {m n} (H : Matrix m n) where

open import Coding.SyndromeSearch using (Bits; module Table)
open Table H
open import Coding.LeaderClosure H using (IsLeader; subset-downward)
open import Probability.AdjacentShells using (Increasing; shell; size; adjacent; average-monotone)
open import Data.Bool.Base using (Bool; false; true)
import Data.Bool.Properties as B
open import Data.List.Base as L using (List; []; _∷_; _++_)
open import Data.Vec.Base as V using ()
import Data.Vec.Properties as VP
open import Data.Nat.Base using (zero; suc; _*_; _≤_; z≤n)
import Data.Nat.Properties as N
import Data.Fin.Base as F
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

failure : Bits n → ℕ
failure a with VP.≡-dec B._≟_ (Minimum.leader (syndrome a)) a
... | yes _ = 0
... | no _ = 1

private
  -- Pad shorter lists and ignore excess coordinates. On a shell of the
  -- stated length this simply converts the list to its vector.
  word : ∀ k → List Bool → Bits k
  word zero xs = V.[]
  word (suc k) [] = false V.∷ word k []
  word (suc k) (b ∷ xs) = b V.∷ word k xs

  included : ∀ k pre post i → V.lookup (word k (pre ++ false ∷ post)) i ≡ true →
                              V.lookup (word k (pre ++ true ∷ post)) i ≡ true
  included (suc k) [] post F.zero ()
  included (suc k) [] post (F.suc i) h = h
  included (suc k) (b ∷ pre) post F.zero h = h
  included (suc k) (b ∷ pre) post (F.suc i) = included k pre post i

  increasing : ∀ a b → (∀ i → V.lookup a i ≡ true → V.lookup b i ≡ true) → failure a ≤ failure b
  increasing a b inc with VP.≡-dec B._≟_ (Minimum.leader (syndrome a)) a | VP.≡-dec B._≟_ (Minimum.leader (syndrome b)) b
  ... | yes _ | _ = z≤n
  ... | no _ | no _ = N.≤-refl
  ... | no ne | yes h = ⊥-elim (ne (subset-downward a b inc h))

  bad = λ xs → failure (word n xs)
  up : Increasing bad
  up pre post = increasing _ _ (included n pre post)

-- Zero-padding extends the incidence inequality to all z,o. At length
-- n the two counts concern this code's unmodified error vectors.
uncorrectable : ℕ → ℕ → ℕ
uncorrectable z o = shell z o bad

shell-monotone : ∀ z o → suc z * uncorrectable (suc z) o ≤ suc o * uncorrectable z (suc o)
shell-monotone z o = adjacent z o bad up

-- At length n these are exact failure counts times the opposite shell size.
failure-fraction-monotone : ∀ z o → uncorrectable (suc z) o * size z (suc o)
                                   ≤ uncorrectable z (suc o) * size (suc z) o
failure-fraction-monotone z o = average-monotone z o bad up
