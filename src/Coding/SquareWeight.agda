{-# OPTIONS --safe --without-K #-}
-- Squares in a binary group algebra of odd order keep their weight.
--
-- With the setting of `Coding.ProductWeight` and a = b = c, the pair count
-- is N_k = D_k + 2·off_k with D_k = #{i ∈ c : i ⊕ i = k} (`split`). If
-- doubling hits each k at most once (`doubling`; true when |G| is odd),
-- then D_k ∈ {0, 1}, parity(N_k) = D_k and Σ_k D_k = |c|, so
--   wt(c²) = wt(c)                                            (`square`).
-- This is the equality case behind the exact near-codeword weights of
-- ePrint 2025/2218 Prop. 2.4 (odd circulant size r).
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.List.Base using (List)
open import Data.Nat.Base using (_≤_)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Coding.SquareWeight {I : Set} (_≟_ : DecidableEquality I) (ks : List I)
  (_⊕_ : I → I → I) (comm : ∀ i j → i ⊕ j ≡ j ⊕ i) where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (total; total-cong)
open import Probability.ListTotals using (total-scale)
open import Probability.Finite using (total-swap; total-mono)
open import Coding.ProductWeight _≟_ ks _⊕_ comm hiding (C)

parity-even : ∀ d m → parity (d + 2 * m) ≡ parity d
parity-even d zero = cong parity (N.+-identityʳ d)
parity-even d (suc m) = trans (cong parity (lemma d m)) (parity-even d m)
  where
  open import Data.Nat.Tactic.RingSolver using (solve-∀)
  lemma : ∀ d m → d + 2 * suc m ≡ suc (suc (d + 2 * m))
  lemma = solve-∀

parity-small : ∀ d → d ≤ 1 → parity d ≡ d
parity-small zero _ = refl
parity-small (suc zero) _ = refl
parity-small (suc (suc d)) (s≤s ())

module _ (c : I → Bool) (once : ∀ x → total (is x) ks ≡ 1)
         (doubling : ∀ k → total (λ i → is (i ⊕ i) k) ks ≤ 1) where

  private
    C : I → ℕ
    C i = bit (c i ∧ c i)

    D : I → ℕ
    D k = total (λ i → C i * C i * is (i ⊕ i) k) ks

    sym-k : ∀ k → Symmetric (λ i j → C i * C j * is (i ⊕ j) k)
    sym-k k i j = cong₂ _*_ (N.*-comm (C i) (C j)) (cong (λ x → is x k) (comm i j))

    -- c ∧ c = c, so A = B = C in `count`.
    count-split : ∀ k → count c c once k ≡ D k + 2 * pairs c c once k
    count-split k = trans (total-cong (λ i → total-cong (λ j → cong (_* is (i ⊕ j) k) (cong₂ _*_ (same (c i)) (same (c j)))) ks) ks)
      (split _ (sym-k k) ks)
      where
      same : ∀ x → bit x ≡ bit (x ∧ x)
      same false = refl
      same true = refl

    small : ∀ x n → bit x * bit x * n ≤ n
    small false n = z≤n
    small true n = N.≤-reflexive (N.+-identityʳ n)

    D≤1 : ∀ k → D k ≤ 1
    D≤1 k = N.≤-trans (total-mono (λ i → small (c i ∧ c i) (is (i ⊕ i) k)) ks) (doubling k)

  square : product c c once ≡ total C ks
  square = trans (total-cong (λ k → trans (cong parity (count-split k))
      (trans (parity-even (D k) (pairs c c once k)) (parity-small (D k) (D≤1 k)))) ks)
    (trans (total-swap (λ k i → C i * C i * is (i ⊕ i) k) ks ks)
      (total-cong (λ i → trans (total-scale (C i * C i) (is (i ⊕ i)) ks)
        (trans (cong (C i * C i *_) (once (i ⊕ i))) (trans (N.*-identityʳ _) (idem (c i ∧ c i))))) ks))
    where
    idem : ∀ x → bit x * bit x ≡ bit x
    idem false = refl
    idem true = refl
