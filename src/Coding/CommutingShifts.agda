{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Coding.CommutingShifts (R : CommutativeRing 0ℓ 0ℓ) where

open CommutativeRing R
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
import Relation.Binary.PropositionalEquality as E
open import Algebra.FiniteSums R
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as M
open import Fourier.Enumeration
import Fourier.GroupConvolution R as Conv
import Fourier.Convolution R as Push

module Family {m n} (s : Fin m → Fin n → Fin n) where
  act : (Fin m → Carrier) → (Fin n → Carrier) → Fin n → Carrier
  act a f i = sum _ (λ t → a t * f (s t i))

  entry : (Fin m → Carrier) → Fin n → Fin n → Carrier
  entry a i j = sum m (λ t → a t * delta (s t i) j)

  matrix-action : ∀ a f i → sum n (λ j → entry a i j * f j) ≈ act a f i
  matrix-action a f i = trans (sum-cong n _ _ (λ j → sym (sum-mulʳ m (f j) _)))
    (trans (sum-swap n m (λ j t → (a t * delta (s t i) j) * f j))
    (sum-cong m _ _ (λ t → trans (sum-cong n _ _ (λ j → *-assoc (a t) (delta (s t i) j) (f j)))
      (trans (sum-mulˡ n (a t) _) (*-cong refl (select n (s t i) f))))))

  expand : ∀ a b f i → act a (act b f) i ≈ sum m (λ t → sum m (λ u → a t * (b u * f (s u (s t i)))))
  expand a b f i = sum-cong m _ _ (λ t → sym (sum-mulˡ m (a t) _))

  commute : (∀ t u i → s u (s t i) E.≡ s t (s u i)) →
    ∀ a b f i → act a (act b f) i ≈ act b (act a f) i
  commute sw a b f i = trans (expand a b f i)
    (trans (sum-swap m m (λ t u → a t * (b u * f (s u (s t i)))))
    (trans (sum-cong m _ _ (λ u → sum-cong m _ _ (λ t →
      E.subst (λ j → a t * (b u * f (s u (s t i))) ≈ b u * (a t * f j))
        (sw t u i) (M.x∙yz≈y∙xz (a t) (b u) (f (s u (s t i))))))) (sym (expand b a f i))))

module GroupAction {n} (G : Group n) where
  open Group G
  shift = λ t i → neg t ∙ i
  module F = Family shift
  swap : ∀ t u i → shift u (shift t i) E.≡ shift t (shift u i)
  swap t u i = E.trans (E.sym (assoc (neg u) (neg t) i))
    (E.trans (E.cong (_∙ i) (comm (neg u) (neg t))) (assoc (neg t) (neg u) i))
  commute = F.commute swap

  -- Literal connection with the original pushforward along group multiplication.
  convolution-action : ∀ a f i → Push.convolution _∙_ a f i ≈ F.act a f i
  convolution-action = Conv.On.fiber-sum G
