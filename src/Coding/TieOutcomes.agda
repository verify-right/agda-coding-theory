{-# OPTIONS --safe --without-K #-}
-- Decoder outcomes from distance comparisons, and the counts that bound
-- them.
--
-- For one error pattern, compare the sent codeword with each of k
-- competitors: `closer` (the competitor is strictly closer to the
-- received word), `equal` or `farther`. The outcome (`outcome`) is `lost`
-- if some competitor is closer, otherwise `tied t` with t the number of
-- equal competitors. Per pattern:
--   * [lost] ≤ #closer and t ≤ #equal (`lost-bound`, `tie-bound`);
--   * #closer ≤ [lost] + #{closer pairs} (`bonferroni`), the second
--     Bonferroni inequality for the events "competitor c is closer".
-- Summed over a list of patterns and exchanged with the sum over
-- competitors (`exchange`), these give
--   F ≤ Σ_c #{e : c closer},   T ≤ Σ_c #{e : c equal},
--   Σ_c #{e : c closer} ≤ F + Σ_{c<c′} #{e : c and c′ closer},
-- the hypotheses of `Coding.TieBound.guarded` and `halves`, and the lower
-- bound F ≥ Σ_c − Σ_{c<c′} on the number of patterns that always fail.
module Coding.TieOutcomes where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Coding.TieBound using (Outcome; lost; tied)

data Comparison : Set where
  closer equal farther : Comparison

private
  bump : Outcome → Outcome
  bump lost = lost
  bump (tied t) = tied (suc t)

  step : Comparison → Outcome → Outcome
  step closer o = lost
  step equal o = bump o
  step farther o = o

-- The outcome against competitors 0, …, k − 1.
outcome : ∀ {k} → (Fin k → Comparison) → Outcome
outcome {zero} c = tied 0
outcome {suc k} c = step (c zero) (outcome (λ i → c (suc i)))

-- Statistics of one outcome.
lostℕ : Outcome → ℕ
lostℕ lost = 1
lostℕ (tied t) = 0

tiesℕ : Outcome → ℕ
tiesℕ lost = 0
tiesℕ (tied t) = t

-- Σ_{i < k} f(i).
sumFin : ∀ {k} → (Fin k → ℕ) → ℕ
sumFin {zero} f = 0
sumFin {suc k} f = f zero + sumFin (λ i → f (suc i))

is-closer is-equal : Comparison → ℕ
is-closer closer = 1
is-closer equal = 0
is-closer farther = 0
is-equal closer = 0
is-equal equal = 1
is-equal farther = 0

-- Number of pairs i < j with both competitors closer.
closer-pairs : ∀ {k} → (Fin k → Comparison) → ℕ
closer-pairs {zero} c = 0
closer-pairs {suc k} c = is-closer (c zero) * sumFin (λ i → is-closer (c (suc i))) + closer-pairs (λ i → c (suc i))

------------------------------------------------------------------------
-- One pattern.

lost-bound : ∀ {k} (c : Fin k → Comparison) → lostℕ (outcome c) ≤ sumFin (λ i → is-closer (c i))
lost-bound {zero} c = z≤n
lost-bound {suc k} c with c zero
... | closer = s≤s z≤n
... | equal = keep (outcome (λ i → c (suc i))) (lost-bound (λ i → c (suc i)))
  where
  keep : ∀ o {b} → lostℕ o ≤ b → lostℕ (bump o) ≤ b
  keep lost h = h
  keep (tied t) h = z≤n
... | farther = lost-bound (λ i → c (suc i))

tie-bound : ∀ {k} (c : Fin k → Comparison) → tiesℕ (outcome c) ≤ sumFin (λ i → is-equal (c i))
tie-bound {zero} c = z≤n
tie-bound {suc k} c with c zero
... | closer = z≤n
... | equal = keep (outcome (λ i → c (suc i))) (tie-bound (λ i → c (suc i)))
  where
  keep : ∀ o {b} → tiesℕ o ≤ b → tiesℕ (bump o) ≤ suc b
  keep lost h = z≤n
  keep (tied t) h = s≤s h
... | farther = tie-bound (λ i → c (suc i))

bonferroni : ∀ {k} (c : Fin k → Comparison) → sumFin (λ i → is-closer (c i)) ≤ lostℕ (outcome c) + closer-pairs c
bonferroni {zero} c = z≤n
bonferroni {suc k} c with c zero
... | closer = s≤s (NP.≤-trans (NP.m≤m+n _ _) (NP.≤-reflexive (cong (_+ closer-pairs (λ i → c (suc i))) (sym (NP.+-identityʳ _)))))
... | equal = NP.≤-trans (bonferroni (λ i → c (suc i))) (NP.+-monoˡ-≤ _ (same (outcome (λ i → c (suc i)))))
  where
  same : ∀ o → lostℕ o ≤ lostℕ (bump o)
  same lost = NP.≤-refl
  same (tied t) = z≤n
... | farther = bonferroni (λ i → c (suc i))

------------------------------------------------------------------------
-- Summing over patterns.

-- Σ_{x ∈ xs} g(x).
total : ∀ {A : Set} → (A → ℕ) → List A → ℕ
total g [] = 0
total g (x ∷ xs) = g x + total g xs

total-mono : ∀ {A : Set} {g h : A → ℕ} → (∀ x → g x ≤ h x) → ∀ xs → total g xs ≤ total h xs
total-mono le [] = z≤n
total-mono le (x ∷ xs) = NP.+-mono-≤ (le x) (total-mono le xs)

-- Σ_x Σ_i f(x, i) = Σ_i Σ_x f(x, i).
exchange : ∀ {k} {A : Set} (f : A → Fin k → ℕ) xs → total (λ x → sumFin (f x)) xs ≡ sumFin (λ i → total (λ x → f x i) xs)
exchange {zero} f [] = refl
exchange {zero} f (x ∷ xs) = exchange {zero} f xs
exchange {suc k} f xs = trans (split xs) (cong (total (λ x → f x zero) xs +_) (exchange (λ x i → f x (suc i)) xs))
  where
  split : ∀ xs → total (λ x → sumFin (f x)) xs ≡ total (λ x → f x zero) xs + total (λ x → sumFin (λ i → f x (suc i))) xs
  split [] = refl
  split (x ∷ xs) = trans (cong (f x zero + sumFin (λ i → f x (suc i)) +_) (split xs)) (swap (f x zero) _ _ _)
    where
    swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    swap a b c d = trans (NP.+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (NP.+-assoc b c d))
                   (trans (cong (_+ d) (NP.+-comm b c)) (NP.+-assoc c b d)))) (sym (NP.+-assoc a c (b + d))))

module _ {A : Set} {k : ℕ} (compare : A → Fin k → Comparison) (xs : List A) where

  -- F, T and the competitor counts.
  F T : ℕ
  F = total (λ x → lostℕ (outcome (compare x))) xs
  T = total (λ x → tiesℕ (outcome (compare x))) xs

  closers equals : Fin k → ℕ
  closers i = total (λ x → is-closer (compare x i)) xs
  equals i = total (λ x → is-equal (compare x i)) xs

  pairs : ℕ
  pairs = total (λ x → closer-pairs (compare x)) xs

  -- F ≤ Σ_c #{e : c closer}.
  losses-bound : F ≤ sumFin closers
  losses-bound = NP.≤-trans (total-mono (λ x → lost-bound (compare x)) xs) (NP.≤-reflexive (exchange (λ x i → is-closer (compare x i)) xs))

  -- T ≤ Σ_c #{e : c equal}.
  ties-bound : T ≤ sumFin equals
  ties-bound = NP.≤-trans (total-mono (λ x → tie-bound (compare x)) xs) (NP.≤-reflexive (exchange (λ x i → is-equal (compare x i)) xs))

  -- Σ_c #{e : c closer} ≤ F + Σ_{c<c′} #{e : c, c′ closer}.
  losses-lower : sumFin closers ≤ F + pairs
  losses-lower = NP.≤-trans (NP.≤-reflexive (sym (exchange (λ x i → is-closer (compare x i)) xs)))
    (NP.≤-trans (total-mono (λ x → bonferroni (compare x)) xs) (NP.≤-reflexive (total-+ xs)))
    where
    total-+ : ∀ xs → total (λ x → lostℕ (outcome (compare x)) + closer-pairs (compare x)) xs
                   ≡ total (λ x → lostℕ (outcome (compare x))) xs + total (λ x → closer-pairs (compare x)) xs
    total-+ [] = refl
    total-+ (x ∷ xs) = trans (cong (lostℕ (outcome (compare x)) + closer-pairs (compare x) +_) (total-+ xs))
      (solve (lostℕ (outcome (compare x))) (closer-pairs (compare x)) _ _)
      where
      solve : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
      solve a b c d = trans (NP.+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (NP.+-assoc b c d))
                   (trans (cong (_+ d) (NP.+-comm b c)) (NP.+-assoc c b d)))) (sym (NP.+-assoc a c (b + d))))

------------------------------------------------------------------------
-- The hypotheses of TieBound, from the competitor counts.

open import Data.List.Base using (length)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _-_) renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _≤_ to _≤ℚ_)
import Data.Rational.Properties as QP
import Coding.TieBound as TB
open TB using (⟦_⟧; ⟦+⟧; ⟦≤⟧)

module Certified {A : Set} {k : ℕ} (compare : A → Fin k → Comparison) (xs : List A) where

  outcomes : List Outcome
  outcomes = map (λ x → outcome (compare x)) xs

  losses≡ : TB.losses outcomes ≡ ⟦ F compare xs ⟧
  losses≡ = go xs
    where
    go : ∀ xs → TB.losses (map (λ x → outcome (compare x)) xs) ≡ ⟦ F compare xs ⟧
    go [] = refl
    go (x ∷ xs) with outcome (compare x)
    ... | lost = cong (1ℚ +ℚ_) (go xs)
    ... | tied t = go xs

  others≡ : TB.others outcomes ≡ ⟦ T compare xs ⟧
  others≡ = go xs
    where
    go : ∀ xs → TB.others (map (λ x → outcome (compare x)) xs) ≡ ⟦ T compare xs ⟧
    go [] = refl
    go (x ∷ xs) with outcome (compare x)
    ... | lost = go xs
    ... | tied t = trans (cong₂ _+ℚ_ (pred-of ⟦ t ⟧) (go xs)) (sym (⟦+⟧ t _))
      where
      pred-of : ∀ x → (1ℚ +ℚ x) - 1ℚ ≡ x
      pred-of = solve-∀
        where open import Data.Rational.Tactic.RingSolver using (solve-∀)

  size≡ : TB.size outcomes ≡ ⟦ length xs ⟧
  size≡ = go xs
    where
    go : ∀ xs → TB.size (map (λ x → outcome (compare x)) xs) ≡ ⟦ length xs ⟧
    go [] = refl
    go (x ∷ xs) = cong (1ℚ +ℚ_) (go xs)

  U K : ℚ
  U = ⟦ sumFin (closers compare xs) ⟧
  K = ⟦ sumFin (equals compare xs) ⟧

  -- `guarded` with U = Σ_c #{e : c closer}, K = Σ_c #{e : c equal}, when U ≤ C.
  guarded : sumFin (closers compare xs) ≤ length xs →
    let z = TB.size outcomes - U in z *ℚ z *ℚ (z +ℚ K) ≤ℚ (z +ℚ K) *ℚ (z +ℚ K) *ℚ TB.successes outcomes
  guarded U≤C = TB.guarded outcomes U K
    (subst (_≤ℚ U) (sym losses≡) (⟦≤⟧ (losses-bound compare xs)))
    (subst (_≤ℚ K) (sym others≡) (⟦≤⟧ (ties-bound compare xs)))
    (subst (U ≤ℚ_) (sym size≡) (⟦≤⟧ U≤C))
    (TB.nonnegative (sumFin (equals compare xs)))
    where open import Relation.Binary.PropositionalEquality using (subst)

  -- Expected failures ≤ U + K/2.
  halves : TB.two *ℚ TB.failures outcomes ≤ℚ TB.two *ℚ U +ℚ K
  halves = QP.≤-trans (TB.halves outcomes)
    (QP.+-mono-≤ (QP.*-monoˡ-≤-nonNeg TB.two (subst (_≤ℚ U) (sym losses≡) (⟦≤⟧ (losses-bound compare xs))))
                 (subst (_≤ℚ K) (sym others≡) (⟦≤⟧ (ties-bound compare xs))))
    where open import Relation.Binary.PropositionalEquality using (subst)

  -- Bonferroni lower bound: Σ_c #{e : c closer} ≤ (C − S) + Σ_{c<c′} #{e : c, c′ closer}.
  lower : ⟦ sumFin (closers compare xs) ⟧ ≤ℚ TB.failures outcomes +ℚ ⟦ pairs compare xs ⟧
  lower = QP.≤-trans (⟦≤⟧ (losses-lower compare xs))
    (subst (_≤ℚ TB.failures outcomes +ℚ ⟦ pairs compare xs ⟧) (sym (⟦+⟧ (F compare xs) (pairs compare xs)))
      (QP.+-monoˡ-≤ ⟦ pairs compare xs ⟧ (subst (_≤ℚ TB.failures outcomes) losses≡ (TB.lost-fail outcomes))))
    where open import Relation.Binary.PropositionalEquality using (subst)
