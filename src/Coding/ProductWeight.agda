{-# OPTIONS --safe --without-K #-}
-- Weight of a product in a binary group algebra F₂[G], G finite abelian.
--
-- For a, b ⊆ G with u = |a ∩ b| (`product-weight`):
--   wt(a·b) + u² ≤ wt(a)·wt(b) + u,  i.e.  wt(a·b) ≤ wt(a)wt(b) − u(u − 1).
-- The coefficient of k in a·b is the parity of
--   N_k = #{(i, j) : i ∈ a, j ∈ b, i + j = k}.
-- Pairs (i, j), (j, i) with i ≠ j both in a ∩ b have the same sum and
-- cancel; there are u(u − 1) such ordered pairs. Formally: for a symmetric
-- g, Σᵢ Σⱼ g(i,j) = Σᵢ g(i,i) + 2·Σ_{i before j} g(i,j) (`split`), so
-- N_k ≥ C_k with C_k even, and parity(N_k) ≤ N_k − C_k (`parity-gap`).
-- Summing over k: Σ_k N_k = wt(a)wt(b) and Σ_k C_k = u² − u.
-- Source: ePrint 2025/2218 (QC syndrome analysis), the generalization of
-- its Proposition 2.4 stated in our audit report; this proof is ours.
-- G is given by its element list `ks`, decidable equality and a
-- commutative operation whose results occur exactly once in `ks`
-- (`once`); associativity is not needed.
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Coding.ProductWeight {I : Set} (_≟_ : DecidableEquality I) (ks : List I)
  (_⊕_ : I → I → I) (comm : ∀ i j → i ⊕ j ≡ j ⊕ i) where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _∸_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Nullary.Decidable using (yes; no)
open import Probability.FixedWeight using (total; total-+; total-cong)
open import Probability.ListTotals using (total-scale)
open import Probability.Finite using (total-swap; total-mono; total-zero)

bit : Bool → ℕ
bit false = 0
bit true = 1

-- [x = k].
is : I → I → ℕ
is x k with x ≟ k
... | yes _ = 1
... | no _ = 0

-- Parity of a natural number.
parity : ℕ → ℕ
parity zero = 0
parity (suc zero) = 1
parity (suc (suc n)) = parity n

-- Σ over ordered pairs (earlier, later) of the list.
off : (I → I → ℕ) → List I → ℕ
off g [] = 0
off g (x ∷ xs) = total (g x) xs + off g xs

Symmetric : (I → I → ℕ) → Set
Symmetric g = ∀ i j → g i j ≡ g j i

split : ∀ g → Symmetric g → ∀ xs →
  total (λ i → total (g i) xs) xs ≡ total (λ i → g i i) xs + 2 * off g xs
split g s [] = refl
split g s (x ∷ xs) = begin
  (g x x + total (g x) xs) + total (λ i → g i x + total (g i) xs) xs
    ≡⟨ cong ((g x x + total (g x) xs) +_) (total-+ (λ i → g i x) (λ i → total (g i) xs) xs) ⟩
  (g x x + total (g x) xs) + (total (λ i → g i x) xs + total (λ i → total (g i) xs) xs)
    ≡⟨ cong₂ (λ t r → (g x x + total (g x) xs) + (t + r)) (total-cong (λ i → s i x) xs) (split g s xs) ⟩
  (g x x + T) + (T + (D + 2 * O))
    ≡⟨ shuffle (g x x) T D O ⟩
  (g x x + D) + 2 * (T + O) ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  import Relation.Binary.PropositionalEquality
  T = total (g x) xs
  D = total (λ i → g i i) xs
  O = off g xs
  shuffle : ∀ a t d o → (a + t) + (t + (d + 2 * o)) ≡ (a + d) + 2 * (t + o)
  shuffle = solve-∀

off-mono : ∀ {g h} → (∀ i j → g i j ≤ h i j) → ∀ xs → off g xs ≤ off h xs
off-mono le [] = z≤n
off-mono le (x ∷ xs) = N.+-mono-≤ (total-mono (le x) xs) (off-mono le xs)

off-cong : ∀ {g h} → (∀ i j → g i j ≡ h i j) → ∀ xs → off g xs ≡ off h xs
off-cong e [] = refl
off-cong e (x ∷ xs) = cong₂ _+_ (total-cong (e x) xs) (off-cong e xs)

-- Σ_k off(g_k) = off(Σ_k g_k).
total-off : ∀ (g : I → I → I → ℕ) xs → total (λ k → off (g k) xs) ks ≡ off (λ i j → total (λ k → g k i j) ks) xs
total-off g [] = total-zero ks
total-off g (x ∷ xs) =
  trans (total-+ (λ k → total (g k x) xs) (λ k → off (g k) xs) ks)
    (cong₂ _+_ (total-swap (λ k j → g k x j) ks xs) (total-off g xs))

private
  lift : ∀ m → suc (suc (2 * m)) ≡ 2 * suc m
  lift = solve-∀

-- parity(N) + 2m ≤ N when 2m ≤ N.
parity-gap : ∀ m n → 2 * m ≤ n → parity n + 2 * m ≤ n
parity-gap zero n _ = sub n
  where
  sub : ∀ n → parity n + 0 ≤ n
  sub zero = z≤n
  sub (suc zero) = s≤s z≤n
  sub (suc (suc n)) = N.≤-trans (sub n) (N.≤-trans (N.n≤1+n n) (N.n≤1+n (suc n)))
parity-gap (suc m) (suc (suc n)) le =
  N.≤-trans (N.≤-reflexive (step (parity n) m)) (s≤s (s≤s (parity-gap m n (down le))))
  where
  step : ∀ p m → p + 2 * suc m ≡ 2 + (p + 2 * m)
  step = solve-∀
  down : 2 * suc m ≤ suc (suc n) → 2 * m ≤ n
  down le = N.≤-pred (N.≤-pred (N.≤-trans (N.≤-reflexive (lift m)) le))
parity-gap (suc m) zero le with () ← N.≤-trans (N.≤-reflexive (lift m)) le
parity-gap (suc m) (suc zero) le with s≤s () ← N.≤-trans (N.≤-reflexive (lift m)) le

module _ (a b : I → Bool) (once : ∀ x → total (is x) ks ≡ 1) where

  A B C : I → ℕ
  A i = bit (a i)
  B i = bit (b i)
  C i = bit (a i ∧ b i)

  wt : (I → ℕ) → ℕ
  wt f = total f ks

  -- N_k and the product weight Σ_k parity(N_k).
  count : I → ℕ
  count k = total (λ i → total (λ j → A i * B j * is (i ⊕ j) k) ks) ks

  product : ℕ
  product = total (λ k → parity (count k)) ks

  -- Ordered common pairs, i before j, with sum k.
  pairs : I → ℕ
  pairs k = off (λ i j → C i * C j * is (i ⊕ j) k) ks

  private
    sym-k : ∀ k → Symmetric (λ i j → C i * C j * is (i ⊕ j) k)
    sym-k k i j = cong₂ _*_ (N.*-comm (C i) (C j)) (cong (λ x → is x k) (comm i j))

    common≤ : ∀ x y → bit (x ∧ y) ≤ bit x
    common≤ false y = z≤n
    common≤ true false = z≤n
    common≤ true true = s≤s z≤n

    common≤′ : ∀ x y → bit (x ∧ y) ≤ bit y
    common≤′ false false = z≤n
    common≤′ false true = z≤n
    common≤′ true y = N.≤-refl

    -- 2·pairs(k) ≤ N_k.
    pairs≤ : ∀ k → 2 * pairs k ≤ count k
    pairs≤ k = N.≤-trans (N.m≤n+m (2 * pairs k) (total (λ i → C i * C i * is (i ⊕ i) k) ks)) (N.≤-trans (N.≤-reflexive (sym (split _ (sym-k k) ks)))
      (total-mono (λ i → total-mono (λ j → N.*-monoˡ-≤ (is (i ⊕ j) k)
        (N.*-mono-≤ (common≤ (a i) (b i)) (common≤′ (a j) (b j)))) ks) ks))

    bit-idem : ∀ x → bit x * bit x ≡ bit x
    bit-idem false = refl
    bit-idem true = refl

    -- Σ_i Σ_j f i g j = (Σ f)(Σ g).
    product-sum : ∀ (f g : I → ℕ) → total (λ i → total (λ j → f i * g j) ks) ks ≡ wt f * wt g
    product-sum f g = trans (total-cong (λ i → total-scale (f i) g ks) ks)
      (trans (total-cong (λ i → N.*-comm (f i) (wt g)) ks) (trans (total-scale (wt g) f ks) (N.*-comm (wt g) (wt f))))

    once-scaled : ∀ c x → total (λ k → c * is x k) ks ≡ c
    once-scaled c x = trans (total-scale c (is x) ks) (trans (cong (c *_) (once x)) (N.*-identityʳ c))

    -- Σ_k N_k = wt(a)·wt(b).
    total-count : total count ks ≡ wt A * wt B
    total-count = trans (total-swap (λ k i → total (λ j → A i * B j * is (i ⊕ j) k) ks) ks ks)
      (trans (total-cong (λ i → trans (total-swap (λ k j → A i * B j * is (i ⊕ j) k) ks ks)
        (total-cong (λ j → once-scaled (A i * B j) (i ⊕ j)) ks)) ks) (product-sum A B))

    -- Σ_k pairs(k) = off(C C).
    total-pairs : total pairs ks ≡ off (λ i j → C i * C j) ks
    total-pairs = trans (total-off (λ k i j → C i * C j * is (i ⊕ j) k) ks)
      (off-cong (λ i j → once-scaled (C i * C j) (i ⊕ j)) ks)

    -- u² = u + 2·off(C C).
    square : wt C * wt C ≡ wt C + 2 * off (λ i j → C i * C j) ks
    square = trans (sym (product-sum C C))
      (trans (split (λ i j → C i * C j) (λ i j → N.*-comm (C i) (C j)) ks)
        (cong (_+ 2 * off (λ i j → C i * C j) ks) (total-cong (λ i → bit-idem (a i ∧ b i)) ks)))

  -- wt(a·b) + u² ≤ wt(a)·wt(b) + u.
  product-weight : product + wt C * wt C ≤ wt A * wt B + wt C
  product-weight = begin
    product + wt C * wt C                                   ≡⟨ cong (product +_) square ⟩
    product + (wt C + 2 * off (λ i j → C i * C j) ks)       ≡⟨ reorder product (wt C) _ ⟩
    (product + 2 * off (λ i j → C i * C j) ks) + wt C       ≡⟨ cong (λ t → (product + 2 * t) + wt C) (sym total-pairs) ⟩
    (product + 2 * total pairs ks) + wt C                   ≡⟨ cong (_+ wt C) (sym (trans (total-+ (λ k → parity (count k)) (λ k → 2 * pairs k) ks)
                                                                 (cong (product +_) (total-scale 2 pairs ks)))) ⟩
    total (λ k → parity (count k) + 2 * pairs k) ks + wt C  ≤⟨ N.+-monoˡ-≤ (wt C) (total-mono (λ k → parity-gap (pairs k) (count k) (pairs≤ k)) ks) ⟩
    total count ks + wt C                                   ≡⟨ cong (_+ wt C) total-count ⟩
    wt A * wt B + wt C ∎
    where
    open N.≤-Reasoning
    reorder : ∀ p c t → p + (c + t) ≡ (p + t) + c
    reorder = solve-∀
