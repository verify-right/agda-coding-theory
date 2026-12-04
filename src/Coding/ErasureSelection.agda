{-# OPTIONS --safe --without-K #-}
-- Fixed-count erasure selection: n positions with distinct keys (a
-- reliability with ties broken by position) and error flags. The ϵ
-- positions with the smallest keys are erased; position i is kept when
-- at least ϵ keys are below its key (`kept`). The outer
-- errors-and-erasures decoder sees K = #{kept errors} (`K`).
--
-- Characterization by a key threshold θ, with
--   A(θ) = #{errors with key ≥ θ},   C(θ) = #{correct with key ≥ θ}:
--   r ≤ A(θ) and C(θ) + r ≤ n − ϵ  ⇒  r ≤ K           (`Keys.witness`)
--   K = A(θ) and K + C(θ) = n − ϵ for θ the smallest kept key
--                                                      (`Keys.exact`).
-- Consequence (`compare`): if every threshold sees at least as many
-- errors and at most as many correct positions, K can only grow. This is
-- the counting core of Lemma 4 of ePrint 2026/656 (failure of the
-- partition-based errors-and-erasures decoder is monotone in the states).
-- The ranks of the keys form a bijection onto Fin n by the counting
-- pigeonhole principle (`Probability.Finite.Map.Injective.bijective`),
-- which gives exactly n − ϵ kept positions (`Keys.kept-count`).
module Coding.ErasureSelection where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≤_; _<_; _≤ᵇ_; _<ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; not; _∧_; T; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ<)
import Data.Fin.Properties as FP
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.Any using (Any; here; there; any?)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; _×_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Nullary.Decidable using (Dec; yes; no; does)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FixedWeight using (count; count-cong; count-map; count-total)
open import Probability.Finite using (Finite; fin; elements; module Map; sum; does-true)

------------------------------------------------------------------------
-- Counting lemmas.

private
  ≡→T : ∀ {b} → b ≡ true → T b
  ≡→T refl = tt

  T→≡ : ∀ {b} → T b → b ≡ true
  T→≡ {true} _ = refl

  ≤ᵇ-true : ∀ {m n} → m ≤ n → (m ≤ᵇ n) ≡ true
  ≤ᵇ-true le = T→≡ (NP.≤⇒≤ᵇ le)

  ≤ᵇ-false : ∀ {m n} → n < m → (m ≤ᵇ n) ≡ false
  ≤ᵇ-false {m} {n} lt with m ≤ᵇ n in e
  ... | false = refl
  ... | true = ⊥-elim (NP.<⇒≱ lt (NP.≤ᵇ⇒≤ m n (≡→T e)))

  <ᵇ-true : ∀ {m n} → m < n → (m <ᵇ n) ≡ true
  <ᵇ-true lt = T→≡ (NP.<⇒<ᵇ lt)

  <ᵇ-false : ∀ {m n} → n ≤ m → (m <ᵇ n) ≡ false
  <ᵇ-false {m} {n} le with m <ᵇ n in e
  ... | false = refl
  ... | true = ⊥-elim (NP.<⇒≱ (NP.<ᵇ⇒< m n (≡→T e)) le)

  true≢false : ∀ {b} → b ≡ true → b ≡ false → ⊥
  true≢false refl ()

  ∧-left : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
  ∧-left {true} _ = refl

  ∧-right : ∀ {a b} → (a ∧ b) ≡ true → b ≡ true
  ∧-right {true} e = e

  ∧-intro : ∀ {a b} → a ≡ true → b ≡ true → (a ∧ b) ≡ true
  ∧-intro refl refl = refl

  not-true : ∀ {b} → not b ≡ true → b ≡ false
  not-true {false} _ = refl

-- Counting is monotone along a pointwise implication on the listed elements.
count-imp : ∀ {A : Set} {p q : A → Bool} xs → All (λ x → p x ≡ true → q x ≡ true) xs → count p xs ≤ count q xs
count-imp [] [] = z≤n
count-imp {p = p} {q} (x ∷ xs) (h ∷ hs) with p x in e | q x in e′
... | false | false = count-imp xs hs
... | false | true = NP.m≤n⇒m≤1+n (count-imp xs hs)
... | true | true = s≤s (count-imp xs hs)
... | true | false with () ← h refl

-- Strictly fewer when some listed element satisfies q but not p.
count-strict : ∀ {A : Set} {p q : A → Bool} xs → All (λ x → p x ≡ true → q x ≡ true) xs →
  Any (λ x → q x ≡ true × p x ≡ false) xs → count p xs < count q xs
count-strict {p = p} {q} (x ∷ xs) (h ∷ hs) (here (qx , px)) rewrite qx | px = s≤s (count-imp xs hs)
count-strict {p = p} {q} (x ∷ xs) (h ∷ hs) (there w) with p x in e | q x in e′
... | false | false = count-strict xs hs w
... | false | true = NP.m≤n⇒m≤1+n (count-strict xs hs w)
... | true | true = s≤s (count-strict xs hs w)
... | true | false with () ← h refl

-- count p = count (q ∧ p) + count (¬q ∧ p).
count-split : ∀ {A : Set} (q p : A → Bool) xs → count p xs ≡ count (λ x → q x ∧ p x) xs + count (λ x → not (q x) ∧ p x) xs
count-split q p [] = refl
count-split q p (x ∷ xs) with q x | p x
... | true | true = cong suc (count-split q p xs)
... | true | false = count-split q p xs
... | false | true = trans (cong suc (count-split q p xs)) (sym (NP.+-suc _ _))
... | false | false = count-split q p xs

-- A positive count has a witness.
present : ∀ {A : Set} (p : A → Bool) xs {m} → count p xs ≡ suc m → Any (λ x → p x ≡ true) xs
present p (x ∷ xs) e with p x in px
... | true = here px
... | false = there (present p xs e)

-- A property of one position, as an Any over the listed positions.
at : ∀ {n} {P : Fin n → Set} i → P i → Any P (elements (fin n))
at {n} i p = Data.List.Relation.Unary.Any.map (λ { refl → p }) (Finite.listed (fin n) i)
  where import Data.List.Relation.Unary.Any

all-of : ∀ {A : Set} {P : A → Set} → (∀ x → P x) → ∀ xs → All P xs
all-of h [] = []
all-of h (x ∷ xs) = h x ∷ all-of h xs

all-listed : ∀ {n} {P : Fin n → Set} → (∀ i → P i) → All P (elements (fin n))
all-listed {n} h = all-of h (elements (fin n))

------------------------------------------------------------------------
-- Positions with keys and error flags.

positions : ∀ {n} → List (Fin n)
positions {n} = elements (fin n)

module _ {n : ℕ} (key : Fin n → ℕ) where

  -- Number of keys below that of i.
  below : Fin n → ℕ
  below i = count (λ j → key j <ᵇ key i) positions

  kept : ℕ → Fin n → Bool
  kept ϵ i = ϵ ≤ᵇ below i

  -- Kept errors.
  K : ℕ → (Fin n → Bool) → ℕ
  K ϵ err = count (λ i → err i ∧ kept ϵ i) positions

  -- Errors and correct positions with key at least θ.
  A C : (Fin n → Bool) → ℕ → ℕ
  A err θ = count (λ i → err i ∧ (θ ≤ᵇ key i)) positions
  C err θ = count (λ i → not (err i) ∧ (θ ≤ᵇ key i)) positions

private
  count-true : ∀ n → count (λ (_ : Fin n) → true) (elements (fin n)) ≡ n
  count-true zero = refl
  count-true (suc n) = cong suc (trans (count-map (λ _ → true) suc (elements (fin n))) (count-true n))

  ≤ᵇ-suc : ∀ e y → (suc e ≤ᵇ suc y) ≡ (e ≤ᵇ y)
  ≤ᵇ-suc zero y = refl
  ≤ᵇ-suc (suc e) y = refl

  -- #{r < n : ϵ ≤ r} = n − ϵ.
  upper-count : ∀ n ϵ → count (λ (r : Fin n) → ϵ ≤ᵇ toℕ r) (elements (fin n)) ≡ n ∸ ϵ
  upper-count zero ϵ = sym (NP.0∸n≡0 ϵ)
  upper-count (suc n) zero = count-true (suc n)
  upper-count (suc n) (suc ϵ) = trans (count-map (λ r → suc ϵ ≤ᵇ toℕ r) suc (elements (fin n)))
    (trans (count-cong (λ r → ≤ᵇ-suc ϵ (toℕ r)) (elements (fin n))) (upper-count n ϵ))

module Keys {n : ℕ} (key : Fin n → ℕ) (distinct : ∀ {i j} → key i ≡ key j → i ≡ j) where

  private
    below-strict : ∀ {i j} → key i < key j → below key i < below key j
    below-strict {i} {j} lt = count-strict positions
      (all-listed (λ k e → <ᵇ-true (NP.<-trans (NP.<ᵇ⇒< (key k) (key i) (≡→T e)) lt)))
      (at i (<ᵇ-true lt , <ᵇ-false (NP.≤-refl {key i})))

    below-≤ : ∀ {i j} → key i ≤ key j → below key i ≤ below key j
    below-≤ {i} {j} le with NP.m≤n⇒m<n∨m≡n le
    ... | inj₁ lt = NP.<⇒≤ (below-strict lt)
    ... | inj₂ eq = NP.≤-reflexive (cong (below key) (distinct eq))

    -- below i ≤ below j forces key i ≤ key j.
    key-≤ : ∀ {i j} → below key i ≤ below key j → key i ≤ key j
    key-≤ {i} {j} le = NP.≮⇒≥ (λ lt → NP.<⇒≱ (below-strict lt) le)

    below< : ∀ i → below key i < n
    below< i = subst (below key i <_) (count-true n) (count-strict positions
      (all-listed (λ _ _ → refl))
      (at i (refl , <ᵇ-false (NP.≤-refl {key i}))))

    rank : Fin n → Fin n
    rank i = fromℕ< (below< i)

    rank-toℕ : ∀ i → toℕ (rank i) ≡ below key i
    rank-toℕ i = FP.toℕ-fromℕ< (below< i)

    rank-injective : ∀ {i j} → rank i ≡ rank j → i ≡ j
    rank-injective {i} {j} e = distinct (NP.≤-antisym (key-≤ (NP.≤-reflexive b)) (key-≤ (NP.≤-reflexive (sym b))))
      where b = trans (sym (rank-toℕ i)) (trans (cong toℕ e) (rank-toℕ j))

    open Map (fin n) (fin n) rank using (fibre)
    open Map.Injective (fin n) (fin n) rank (cong rank) rank-injective using (bijective; preserves)

  -- Every rank below n is taken.
  surjective : ∀ (r : Fin n) → Σ (Fin n) (λ i → below key i ≡ toℕ r)
  surjective r with Data.List.Relation.Unary.Any.satisfied (present _ positions (bijective refl r))
    where import Data.List.Relation.Unary.Any
  ... | i , e = i , trans (sym (rank-toℕ i)) (cong toℕ (does-true (rank i FP.≟ r) e))

  -- Exactly n − ϵ positions are kept.
  kept-count : ∀ ϵ → count (kept key ϵ) positions ≡ n ∸ ϵ
  kept-count ϵ = trans (count-cong (λ i → cong (ϵ ≤ᵇ_) (sym (rank-toℕ i))) positions)
    (trans (count-total (λ i → ϵ ≤ᵇ toℕ (rank i)) (positions {n}))
      (trans (preserves refl (λ r → if ϵ ≤ᵇ toℕ r then 1 else 0) (λ { refl → refl }))
        (trans (sym (count-total (λ r → ϵ ≤ᵇ toℕ r) (positions {n}))) (upper-count n ϵ))))

  -- Lower bound on the kept errors from any threshold.
  witness : ∀ ϵ err θ r → r ≤ A key err θ → C key err θ + r ≤ n ∸ ϵ → r ≤ K key ϵ err
  witness ϵ err θ r r≤A C+r with any? (λ i → (((θ ≤ᵇ key i) ∧ not (kept key ϵ i)) Data.Bool.Properties.≟ true)) positions
    where import Data.Bool.Properties
  ... | no none = NP.≤-trans r≤A (count-imp positions (all-listed step))
    where
    step : ∀ i → (err i ∧ (θ ≤ᵇ key i)) ≡ true → (err i ∧ kept key ϵ i) ≡ true
    step i e with kept key ϵ i in k
    ... | true = ∧-intro (∧-left e) refl
    ... | false = ⊥-elim (none (at i (∧-intro (∧-right {err i} e) (cong not k))))
  ... | yes some with Data.List.Relation.Unary.Any.satisfied some
    where import Data.List.Relation.Unary.Any
  ...   | i₀ , e = NP.+-cancelˡ-≤ (C key err θ) r (K key ϵ err)
                     (NP.≤-trans C+r (NP.≤-trans (NP.≤-reflexive total)
                       (NP.≤-trans (NP.+-monoʳ-≤ (K key ϵ err) correct≤C) (NP.≤-reflexive (NP.+-comm (K key ϵ err) (C key err θ))))))
    where
    θ≤ : θ ≤ key i₀
    θ≤ = NP.≤ᵇ⇒≤ θ (key i₀) (≡→T (∧-left e))
    -- i₀ is erased, so every kept key exceeds key i₀ ≥ θ.
    erased : below key i₀ < ϵ
    erased = NP.≰⇒> (λ le → true≢false (≤ᵇ-true le) (not-true (∧-right {θ ≤ᵇ key i₀} e)))
    above : ∀ i → kept key ϵ i ≡ true → (θ ≤ᵇ key i) ≡ true
    above i k = ≤ᵇ-true (NP.≤-trans θ≤ (NP.<⇒≤ (NP.≰⇒> (λ le → NP.<⇒≱ (NP.<-≤-trans erased (NP.≤ᵇ⇒≤ ϵ _ (≡→T k))) (below-≤ le)))))
    correct≤C : count (λ i → not (err i) ∧ kept key ϵ i) positions ≤ C key err θ
    correct≤C = count-imp positions (all-listed (λ i e′ → ∧-intro (∧-left {not (err i)} e′) (above i (∧-right {not (err i)} e′))))
    total : n ∸ ϵ ≡ K key ϵ err + count (λ i → not (err i) ∧ kept key ϵ i) positions
    total = trans (sym (kept-count ϵ)) (count-split err (kept key ϵ) positions)

  -- At the smallest kept key the bound is attained.
  exact : ∀ ϵ (lt : ϵ < n) err → let θ = key (proj₁ (surjective (fromℕ< lt))) in
    K key ϵ err ≡ A key err θ × K key ϵ err + C key err θ ≡ n ∸ ϵ
  exact ϵ lt err = count-cong (λ i → cong (err i ∧_) (same i)) positions ,
    trans (cong (K key ϵ err +_) (count-cong (λ i → cong (not (err i) ∧_) (sym (same i))) positions))
      (trans (sym (count-split err (kept key ϵ) positions)) (kept-count ϵ))
    where
    p = proj₁ (surjective (fromℕ< lt))
    θ = key p
    rank-p : below key p ≡ ϵ
    rank-p = trans (proj₂ (surjective (fromℕ< lt))) (FP.toℕ-fromℕ< lt)
    same : ∀ i → kept key ϵ i ≡ (θ ≤ᵇ key i)
    same i with NP.<-cmp (key i) θ
    ... | tri< lt′ _ _ = trans (≤ᵇ-false (subst (below key i <_) rank-p (below-strict lt′))) (sym (≤ᵇ-false lt′))
    ... | tri≈ _ eq _ = trans (≤ᵇ-true (NP.≤-reflexive (trans (sym rank-p) (cong (below key) (distinct (sym eq))))))
                                                          (sym (≤ᵇ-true (NP.≤-reflexive (sym eq))))
    ... | tri> _ _ gt = trans (≤ᵇ-true (NP.<⇒≤ (subst (_< below key i) rank-p (below-strict gt)))) (sym (≤ᵇ-true (NP.<⇒≤ gt)))

-- If every threshold sees at least as many errors and at most as many
-- correct positions, the number of kept errors can only grow.
compare : ∀ {n} (key key′ : Fin n → ℕ) → (∀ {i j} → key i ≡ key j → i ≡ j) → (∀ {i j} → key′ i ≡ key′ j → i ≡ j) →
  ∀ (err err′ : Fin n → Bool) ϵ → (∀ θ → A key err θ ≤ A key′ err′ θ) → (∀ θ → C key′ err′ θ ≤ C key err θ) →
  K key ϵ err ≤ K key′ ϵ err′
compare {n} key key′ d d′ err err′ ϵ more fewer with K key ϵ err in eK
... | zero = z≤n
... | suc m = Keys.witness key′ d′ ϵ err′ θ (suc m) (subst (_≤ A key′ err′ θ) (trans (sym (proj₁ ex)) eK) (more θ))
                 (NP.≤-trans (NP.+-monoˡ-≤ (suc m) (fewer θ)) (NP.≤-reflexive (trans (cong (C key err θ +_) (sym eK)) (trans (NP.+-comm (C key err θ) (K key ϵ err)) (proj₂ ex)))))
  where
  bound : suc m ≤ n ∸ ϵ
  bound = subst (_≤ n ∸ ϵ) eK (NP.≤-trans (count-imp positions (all-listed (λ i e → ∧-right {err i} e)))
            (NP.≤-reflexive (Keys.kept-count key d ϵ)))
  ϵ<n : ϵ < n
  ϵ<n = NP.m∸n≢0⇒n<m (λ z → contra (subst (suc m ≤_) z bound))
    where contra : suc m ≤ 0 → ⊥
          contra ()
  θ = key (proj₁ (Keys.surjective key d (fromℕ< ϵ<n)))
  ex = Keys.exact key d ϵ ϵ<n err
