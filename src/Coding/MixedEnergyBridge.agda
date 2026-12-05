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

------------------------------------------------------------------------
-- The count is the mixed energy (integer form).
--
-- With ι A x = [x ∈ A] ∈ ℤ and |A| = a, |B| = b,
--   energy (ι A) (ι B) = ab + Σ_{k<m} C_A(h_k)·C_B(h_k)    (`energy-count`),
-- from `Fourier.MixedEnergy.On.energy-corr`: split Σ_h at h = e (reached
-- as t ∙ 0) where corr (ι A) e = |A|.

import Data.Integer.Base as ℤ
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Algebra.FiniteSums +-*-commutativeRing using (sum; sum-cong)
open import Fourier.Reindex +-*-commutativeRing using (translate-sum)
import Fourier.MixedEnergy +-*-commutativeRing as ME
open import Data.List.Base using (tabulate; []; _∷_)
import Data.Nat.Properties as NP
import Data.Nat.Base

ind : Bool → ℕ
ind b = if b then 1 else 0

N : ℕ → ℤ.ℤ
N k = ℤ.+ k

ι : Vector n → Fin n → ℤ.ℤ
ι A x = N (ind (A x))

private
  _⊕_ = ℤ._+_
  _⊗_ = ℤ._*_

  sum-count : ∀ {j} {X : Set} (p : X → Bool) (f : Fin j → X) → sum j (λ i → N (ind (p (f i)))) ≡ N (count p (tabulate f))
  sum-count {Data.Nat.Base.zero} p f = refl
    where import Data.Nat.Base
  sum-count {suc j} p f = trans (cong (N (ind (p (f zero))) ⊕_) (sum-count p (λ i → f (suc i)))) (step (p (f zero)) refl)
    where
    step : ∀ b → p (f zero) ≡ b → (N (ind (p (f zero))) ⊕ N (count p (tabulate (λ i → f (suc i))))) ≡ N (count p (tabulate f))
    step true e rewrite e = refl
    step false e rewrite e = refl

  sum-total : ∀ {j} (g : Fin j → ℕ) → sum j (λ i → N (g i)) ≡ N (total g (tabulate (λ i → i)))
  sum-total {Data.Nat.Base.zero} g = refl
    where import Data.Nat.Base
  sum-total {suc j} g = trans (cong (N (g zero) ⊕_) (sum-total (λ i → g (suc i)))) (cong (λ z → N (g zero + z)) (sym (total-tab g)))
    where
    total-tab : ∀ {j} (g : Fin (suc j) → ℕ) → total g (tabulate (λ i → suc i)) ≡ total (λ i → g (suc i)) (tabulate (λ i → i))
    total-tab {j} g = trans (cong (total g) (sym (Data.List.Properties.map-tabulate (λ i → i) suc)))
      (Probability.ListTotals.total-map g suc (tabulate (λ i → i)))
      where import Probability.ListTotals; import Data.List.Properties

  ind-∧ : ∀ x y → (N (ind x) ⊗ N (ind y)) ≡ N (ind (x ∧ y))
  ind-∧ true true = refl
  ind-∧ true false = refl
  ind-∧ false y = refl

  weight-count : ∀ {j} (A : Vector j) → weight A ≡ count A (tabulate (λ i → i))
  weight-count {Data.Nat.Base.zero} A = refl
    where import Data.Nat.Base
  weight-count {suc j} A = cong (ind (A zero) +_) (trans (weight-count (λ i → A (suc i)))
    (trans (sym (count-map A suc (tabulate (λ i → i)))) (cong (count A) (Data.List.Properties.map-tabulate (λ i → i) suc))))
    where import Data.List.Properties

open import Data.Integer.Properties using (pos-+; pos-*)

private
  corr-e : ∀ A → ME.On.corr G (ι A) e ≡ N (weight A)
  corr-e A = trans (sum-cong n _ _ (λ x → trans (cong (λ y → ι A x ⊗ ι A y) (identityʳ x))
      (trans (ind-∧ (A x) (A x)) (cong (λ b → N (ind b)) (Data.Bool.Properties.∧-idem (A x))))))
    (trans (sum-count A (λ i → i)) (cong N (sym (weight-count A))))
    where import Data.Bool.Properties

  corr-shift : ∀ a k A → weight A ≡ a → ME.On.corr G (ι A) (shift k) ≡ N (autocorrelation a k A)
  corr-shift a k A wa = trans (sum-cong n _ _ (λ x → ind-∧ (A x) (A (x ∙ shift k))))
    (trans (sum-count (λ x → A x ∧ A (x ∙ shift k)) (λ i → i))
      (cong N (Probability.FixedWeight.count-cong (λ x → cong (_∧ (A x ∧ A (x ∙ shift k))) (sym (gate wa))) (allFin n))))
    where
    import Probability.FixedWeight
    gate : weight A ≡ a → (weight A ≡ᵇ a) ≡ true
    gate refl = ≡ᵇ-refl (weight A)
      where
      ≡ᵇ-refl : ∀ k → (k ≡ᵇ k) ≡ true
      ≡ᵇ-refl Data.Nat.Base.zero = refl
      ≡ᵇ-refl (suc k) = ≡ᵇ-refl k

  t∙0 : t ∙ zero ≡ e
  t∙0 = inverseˡ zero

-- energy(ι A, ι B) = ab + Σ_{h≠0} C_A(h)·C_B(h) for |A| = a, |B| = b.
energy-count : ∀ a b A B → weight A ≡ a → weight B ≡ b →
  ME.On.energy G (ι A) (ι B) ≡ N (a * b + total (λ k → autocorrelation a k A * autocorrelation b k B) (allFin m))
energy-count a b A B wa wb = begin
  ME.On.energy G (ι A) (ι B)
    ≡⟨ ME.On.energy-corr G (ι A) (ι B) ⟩
  sum n F
    ≡⟨ sym (translate-sum G t F) ⟩
  F (t ∙ zero) ⊕ sum m (λ k → F (shift k))
    ≡⟨ cong₂ _⊕_ (trans (cong F t∙0) (cong₂ _⊗_ (trans (corr-e A) (cong N wa)) (trans (corr-e B) (cong N wb))))
         (sum-cong m _ _ (λ k → trans (cong₂ _⊗_ (corr-shift a k A wa) (corr-shift b k B wb)) (sym (pos-* (autocorrelation a k A) (autocorrelation b k B))))) ⟩
  (N a ⊗ N b) ⊕ sum m (λ k → N (autocorrelation a k A * autocorrelation b k B))
    ≡⟨ cong₂ _⊕_ (sym (pos-* a b)) (sum-total (λ k → autocorrelation a k A * autocorrelation b k B)) ⟩
  N (a * b) ⊕ N (total (λ k → autocorrelation a k A * autocorrelation b k B) (allFin m))
    ≡⟨ sym (pos-+ (a * b) _) ⟩
  N (a * b + total (λ k → autocorrelation a k A * autocorrelation b k B) (allFin m)) ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  import Relation.Binary.PropositionalEquality
  open Relation.Binary.PropositionalEquality using (cong₂)
  F = λ h → ME.On.corr G (ι A) h ⊗ ME.On.corr G (ι B) h
