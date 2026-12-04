{-# OPTIONS --safe --without-K #-}
-- Partition-based errors-and-erasures decoding (ePrint 2026/656, Section
-- 4.3). Position i has a state (eᵢ, αᵢ): whether inner decoding was wrong,
-- and its reliability. The ϵ least reliable positions are erased (ties by
-- position); the outer decoder fails when more than t kept positions are
-- wrong (`fails`, t = t_ϵ of the paper).
--
-- States are ordered from best to worst (`_⊑_`, the order (6) of the
-- paper): correct with high reliability ⊑ correct with low reliability ⊑
-- wrong with low reliability ⊑ wrong with high reliability.
--   * `kept-errors-mono`: the number of kept wrong positions is monotone
--     in the product order (Lemma 4 of the paper), via the threshold
--     characterization of `Coding.ErasureSelection`.
--   * `dfr-dominated`: for independent positions, replacing each
--     position's state law by one that dominates it in this order can
--     only increase the failure probability (Proposition 6), by the
--     hybrid argument of agda-probability `Probability.Dominance`.
--   * `thresholds`: on this total order, dominance follows from the
--     threshold inequalities (Lemma 5 checks exactly these).
module Coding.PartitionErasures where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; _≤ᵇ_; _<ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; not; _∧_; T; if_then_else_)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Data.Vec.Base using (Vec; lookup; _[_]≔_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (List)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Coding.ErasureSelection using (K; A; C; compare; count-imp; all-listed; positions)

-- (wrong?, reliability).
State : Set
State = Bool × ℕ

-- x ⊑ y: y is at least as bad as x.
data _⊑_ : State → State → Set where
  correct : ∀ {a b} → b ≤ a → (false , a) ⊑ (false , b)
  cross : ∀ {a b} → (false , a) ⊑ (true , b)
  wrong : ∀ {a b} → a ≤ b → (true , a) ⊑ (true , b)

_⊑?_ : ∀ x y → Dec (x ⊑ y)
(false , a) ⊑? (false , b) with b NP.≤? a
... | yes le = yes (correct le)
... | no ¬le = no λ { (correct le) → ¬le le }
(false , a) ⊑? (true , b) = yes cross
(true , a) ⊑? (false , b) = no λ ()
(true , a) ⊑? (true , b) with a NP.≤? b
... | yes le = yes (wrong le)
... | no ¬le = no λ { (wrong le) → ¬le le }

⊑-trans : ∀ {x y z} → x ⊑ y → y ⊑ z → x ⊑ z
⊑-trans (correct p) (correct q) = correct (NP.≤-trans q p)
⊑-trans (correct p) cross = cross
⊑-trans cross (wrong q) = cross
⊑-trans (wrong p) (wrong q) = wrong (NP.≤-trans p q)

⊑-connex : ∀ x y → x ⊑ y ⊎ y ⊑ x
⊑-connex (false , a) (false , b) with NP.≤-total b a
... | inj₁ le = inj₁ (correct le)
... | inj₂ le = inj₂ (correct le)
⊑-connex (false , a) (true , b) = inj₁ cross
⊑-connex (true , a) (false , b) = inj₂ cross
⊑-connex (true , a) (true , b) with NP.≤-total a b
... | inj₁ le = inj₁ (wrong le)
... | inj₂ le = inj₂ (wrong le)

module _ {n : ℕ} where

  -- Reliability with ties broken by position: αᵢ·n + i.
  key : Vec State n → Fin n → ℕ
  key s i = proj₂ (lookup s i) * n + toℕ i

  wrong? : Vec State n → Fin n → Bool
  wrong? s i = proj₁ (lookup s i)

  -- Kept wrong positions after erasing the ϵ least reliable ones.
  kept-errors : ℕ → Vec State n → ℕ
  kept-errors ϵ s = K (key s) ϵ (wrong? s)

  fails : ℕ → ℕ → Vec State n → ℕ
  fails t ϵ s = if t <ᵇ kept-errors ϵ s then 1 else 0

  private
    step : ∀ {a b i j} → a < b → i < n → a * n + i < b * n + j
    step {a} {b} {i} {j} a<b i<n = NP.<-≤-trans (NP.+-monoʳ-< (a * n) i<n)
      (NP.≤-trans (NP.≤-reflexive (NP.+-comm (a * n) n)) (NP.≤-trans (NP.*-monoˡ-≤ n a<b) (NP.m≤m+n (b * n) j)))

    -- a·n + i = b·n + j with i, j < n forces i = j.
    digits : ∀ {a b i j} → i < n → j < n → a * n + i ≡ b * n + j → i ≡ j
    digits {a} {b} {i} {j} i<n j<n e with NP.<-cmp a b
    ... | tri< a<b _ _ = ⊥-elim (NP.<-irrefl e (step a<b i<n))
    ... | tri> _ _ b<a = ⊥-elim (NP.<-irrefl (sym e) (step b<a j<n))
    ... | tri≈ _ refl _ = NP.+-cancelˡ-≡ (a * n) i j e
    distinct : ∀ s {i j} → key s i ≡ key s j → i ≡ j
    distinct s {i} {j} e = FP.toℕ-injective (digits {proj₂ (lookup s i)} {proj₂ (lookup s j)} (FP.toℕ<n i) (FP.toℕ<n j) e)

    ≡→T : ∀ {b} → b ≡ true → T b
    ≡→T refl = tt

    T→≡ : ∀ {b} → T b → b ≡ true
    T→≡ {true} _ = refl

    shift : ∀ {θ a b} i → a ≤ b → (θ ≤ᵇ a * n + i) ≡ true → (θ ≤ᵇ b * n + i) ≡ true
    shift {θ} {a} {b} i le e = T→≡ (NP.≤⇒≤ᵇ (NP.≤-trans (NP.≤ᵇ⇒≤ θ _ (≡→T e)) (NP.+-monoˡ-≤ i (NP.*-monoˡ-≤ n le))))

    -- Per position: worse states add wrong positions above every threshold
    -- and remove correct ones.
    more-wrong : ∀ θ i {x y : State} → x ⊑ y →
      (proj₁ x ∧ (θ ≤ᵇ proj₂ x * n + i)) ≡ true → (proj₁ y ∧ (θ ≤ᵇ proj₂ y * n + i)) ≡ true
    more-wrong θ i (correct _) ()
    more-wrong θ i cross ()
    more-wrong θ i (wrong {a} {b} le) e = shift {θ} {a} {b} i le e

    fewer-correct : ∀ θ i {x y : State} → x ⊑ y →
      (not (proj₁ y) ∧ (θ ≤ᵇ proj₂ y * n + i)) ≡ true → (not (proj₁ x) ∧ (θ ≤ᵇ proj₂ x * n + i)) ≡ true
    fewer-correct θ i (correct {a} {b} le) e = shift {θ} {b} {a} i le e
    fewer-correct θ i cross ()
    fewer-correct θ i (wrong _) ()

  -- Lemma 4 of ePrint 2026/656: worse states keep at least as many wrong positions.
  kept-errors-mono : ∀ ϵ (s s′ : Vec State n) → (∀ i → lookup s i ⊑ lookup s′ i) → kept-errors ϵ s ≤ kept-errors ϵ s′
  kept-errors-mono ϵ s s′ le = compare (key s) (key s′) (distinct s) (distinct s′) (wrong? s) (wrong? s′) ϵ
    (λ θ → count-imp positions (all-listed (λ i → more-wrong θ (toℕ i) (le i))))
    (λ θ → count-imp positions (all-listed (λ i → fewer-correct θ (toℕ i) (le i))))

  fails-mono : ∀ t ϵ (s s′ : Vec State n) → (∀ i → lookup s i ⊑ lookup s′ i) → fails t ϵ s ≤ fails t ϵ s′
  fails-mono t ϵ s s′ le with t <ᵇ kept-errors ϵ s in e | t <ᵇ kept-errors ϵ s′ in e′
  ... | false | _ = z≤n
  ... | true | true = NP.≤-refl
  ... | true | false = ⊥-elim (subst T e′ (NP.<⇒<ᵇ (NP.<-≤-trans (NP.<ᵇ⇒< t _ (≡→T e)) (kept-errors-mono ϵ s s′ le))))

open import Probability.Dominance _⊑_ public using (Dominated; mass; module Coordinates; module Chain)

-- Lemma 5: on this total order, threshold inequalities give dominance.
open Chain _⊑?_ ⊑-trans ⊑-connex public using (above; thresholds)

-- Proposition 6 of ePrint 2026/656: for independent positions whose
-- state laws pᵢ are dominated by p′ᵢ, the failure probability under p is
-- at most that under p′. States range over the list xs.
module _ (xs : List State) where
  open Coordinates xs using (E⃗; coordinatewise; hybrid)

  private
    ⊑-refl : ∀ {x} → x ⊑ x
    ⊑-refl {x} with ⊑-connex x x
    ... | inj₁ le = le
    ... | inj₂ le = le

    update-⊑ : ∀ {n} (v : Vec State n) i {x y} → x ⊑ y → ∀ j → lookup (v [ i ]≔ x) j ⊑ lookup (v [ i ]≔ y) j
    update-⊑ v i {x} {y} le j with j FP.≟ i
    ... | yes refl = subst₂ _⊑_ (sym (Data.Vec.Properties.lookup∘update i v x)) (sym (Data.Vec.Properties.lookup∘update i v y)) le
      where import Data.Vec.Properties
            open import Relation.Binary.PropositionalEquality using (subst₂)
    ... | no j≢i = subst₂ _⊑_ (sym (Data.Vec.Properties.lookup∘update′ j≢i v x)) (sym (Data.Vec.Properties.lookup∘update′ j≢i v y)) ⊑-refl
      where import Data.Vec.Properties
            open import Relation.Binary.PropositionalEquality using (subst₂)

  dfr-dominated : ∀ {n} t ϵ (p p′ : Fin n → State → ℕ) → (∀ i → Dominated xs (p i) (p′ i)) →
    E⃗ p (fails t ϵ) ≤ E⃗ p′ (fails t ϵ)
  dfr-dominated t ϵ p p′ d = hybrid p p′ d (fails t ϵ)
    (coordinatewise (fails t ϵ) (λ i v {x} {y} le → fails-mono t ϵ (v [ i ]≔ x) (v [ i ]≔ y) (update-⊑ v i le)))
