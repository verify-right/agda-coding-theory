{-# OPTIONS --safe --without-K #-}
-- Information sets from Hamming distance, over an alphabet with
-- propositional equality.
--
-- Words that agree on a mask s are within distance holes(s) = n − |s|
-- (`agree-distance`). So a code with minimum distance above n − K has
-- every K-set of positions as an information set (`information`), and
-- so has a code whose decoder corrects every pattern of at most t errors
-- when n = K + 2t (`from-decoder`, via `UniqueDecoding.decoder-distance`).
-- Such codes, Reed–Solomon codes for example, are MDS, and
-- `InformationSet.MDS` applies: a uniform message gives independent,
-- uniform symbols on any K positions.
open import Relation.Binary.Definitions using (DecidableEquality)
import Relation.Binary.PropositionalEquality as P
open import Probability.Finite using (Finite)
module Coding.MDS {A : Set} (FA : Finite (P.setoid A)) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; _∸_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Nullary.Decidable using (yes; no; does)
open P using (_≡_; refl; cong; subst)
open import Coding.InformationSet FA using (agree; gate; ones; holes; ones+holes)
private
  module FA = Finite FA
open import Coding.UniqueDecoding FA._≟_ using (miss; distance; module Code)

private
  ∧-left : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-left true _ = refl

  ∧-right : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-right true e = e

  miss-gate : ∀ b x y → gate b x y ≡ true → miss x y ≤ (if b then 0 else 1)
  miss-gate true x y e with x FA.≟ y
  ... | yes _ = z≤n
  miss-gate false x y _ with x FA.≟ y
  ... | yes _ = z≤n
  ... | no _ = s≤s z≤n

agree-distance : ∀ {n} (s : Vec Bool n) (u v : Vec A n) → agree s u v ≡ true → distance u v ≤ holes s
agree-distance [] [] [] _ = z≤n
agree-distance (b ∷ s) (x ∷ u) (y ∷ v) e =
  NP.+-mono-≤ (miss-gate b x y (∧-left (gate b x y) e)) (agree-distance s u v (∧-right (gate b x y) e))

module _ {M : Set} {n} (encode : M → Vec A n) where
  open Code encode using (DistanceAtLeast; decoder-distance)

  -- Minimum distance above n − K makes every K-set an information set.
  information : ∀ K → DistanceAtLeast (suc (n ∸ K)) →
    ∀ (s : Vec Bool n) → ones s ≡ K → ∀ {m m′} → agree s (encode m) (encode m′) ≡ true → m ≡ m′
  information K far s count {m} {m′} e = far m m′ (s≤s (subst (distance (encode m) (encode m′) ≤_) gaps
    (agree-distance s (encode m) (encode m′) e)))
    where
    gaps : holes s ≡ n ∸ K
    gaps = P.sym (P.trans (cong (_∸ K) (P.sym (ones+holes s)))
      (P.trans (cong (λ o → o + holes s ∸ K) count) (NP.m+n∸m≡n K (holes s))))

  -- A decoder correcting t errors with n = K + 2t: every K-set is an
  -- information set.
  from-decoder : ∀ K t → n ≡ K + (t + t) → (decode : Vec A n → M) →
    (∀ w m → distance w (encode m) ≤ t → decode w ≡ m) →
    ∀ (s : Vec Bool n) → ones s ≡ K → ∀ {m m′} → agree s (encode m) (encode m′) ≡ true → m ≡ m′
  from-decoder K t length decode correct = information K
    (subst (λ d → DistanceAtLeast (suc d)) (P.sym (P.trans (cong (_∸ K) length) (NP.m+n∸m≡n K (t + t))))
      (decoder-distance t decode correct))
