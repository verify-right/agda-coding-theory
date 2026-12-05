{-# OPTIONS --safe --without-K #-}
-- Expected mixed energy of uniform supports in a finite abelian group.
--
-- For a finite abelian group G of order n = m + 1 (`Fourier.Enumeration.
-- Group`), the nonzero shifts are h_k = t ∙ (k + 1), k < m, where t sends
-- 0 to the identity; the pairs {x, x + h_k} have two points. Instantiating
-- `Probability.HypergraphMoment.Small.mixed-energy-any` gives, for uniform
-- independent supports |A| = a, |B| = b,
--   m·Σ_{A,B} (ab + Σ_{h≠0} C_A(h)·C_B(h)) = C(n,a)·C(n,b)·(m·ab + a(a−1)b(b−1)),
-- where C_A(h) = #{x : x ∈ A, x + h ∈ A} (`autocorrelation`). The bracket
-- is the mixed additive energy by `Fourier.MixedEnergy.On.energy-corr`
-- (C_A(0) = a); so E[E(A, B)] = ab + a(a−1)b(b−1)/(n−1).
open import Data.Nat.Base using (ℕ; suc)
open import Fourier.Enumeration using (Group)
module Coding.MixedEnergyBridge {m : ℕ} (G : Group (suc m)) where

open import Data.Nat.Base using (_+_; _*_; _∸_; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; map; allFin; length)
import Data.List.Properties as LP
import Data.List.Relation.Unary.All as All
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Probability.FixedWeight using (Vector; vectors; total; count; count-map; Event; choose; weight)
open import Probability.JointInclusion using (pt; _∪_; weight-two; event-two)
open import Probability.HypergraphMoment using (contained; module Small; energy)

open Group G using (_∙_; e; neg; assoc; inverseˡ; identityˡ; identityʳ)

n = suc m

-- t ∙ 0 = e.
t : Fin n
t = neg zero

shift : Fin m → Fin n
shift k = t ∙ suc k

private
  cancelˡ : ∀ a x y → a ∙ x ≡ a ∙ y → x ≡ y
  cancelˡ a x y eq = trans (sym (back x)) (trans (cong (neg a ∙_) eq) (back y))
    where
    back : ∀ z → neg a ∙ (a ∙ z) ≡ z
    back z = trans (sym (assoc (neg a) a z)) (trans (cong (_∙ z) (inverseˡ a)) (identityˡ z))

  shift≢e : ∀ k → shift k ≢ e
  shift≢e k eq with cancelˡ t (suc k) zero (trans eq (sym (inverseˡ zero)))
  ... | ()

  -- x ≠ x ∙ h for h ≠ e.
  moves : ∀ k x → x ≢ x ∙ shift k
  moves k x eq = shift≢e k (cancelˡ x (shift k) e (trans (sym eq) (sym (identityʳ x))))

pair : Fin m → List (Vector n)
pair k = map (λ x → pt x ∪ pt (x ∙ shift k)) (allFin n)

pair-weight : ∀ k → All.All (λ v → weight v ≡ 2) (pair k)
pair-weight k = Data.List.Relation.Unary.All.Properties.map⁺ (All.tabulate {xs = allFin n} (λ {x} _ → weight-two (moves k x)))
  where import Data.List.Relation.Unary.All.Properties

pair-length : ∀ k → length (pair k) ≡ n
pair-length k = trans (LP.length-map _ (allFin n)) (LP.length-tabulate {n = n} (λ i → i))

shifts : length (allFin m) ≡ n ∸ 1
shifts = LP.length-tabulate {n = m} (λ i → i)

-- C_A(h) on the slice |A| = a.
autocorrelation : ℕ → Fin m → Vector n → ℕ
autocorrelation a k A = count (λ x → (weight A ≡ᵇ a) ∧ (A x ∧ A (x ∙ shift k))) (allFin n)

contained-autocorrelation : ∀ a k A → contained a 2 (pair k) A ≡ autocorrelation a k A
contained-autocorrelation a k A = trans (count-map (λ v → Event v a 2 A) _ (allFin n))
  (Probability.FixedWeight.count-cong (λ x → event-two (moves k x) a A) (allFin n))
  where import Probability.FixedWeight

expected-energy : ∀ a b →
  m * total (λ A → total (λ B → energy (allFin m) pair pair-weight pair-length shifts a b A B) (vectors n)) (vectors n)
    ≡ choose n a * choose n b * (m * (a * b) + a * (a ∸ 1) * (b * (b ∸ 1)))
expected-energy = Small.mixed-energy-any (allFin m) pair pair-weight pair-length shifts
