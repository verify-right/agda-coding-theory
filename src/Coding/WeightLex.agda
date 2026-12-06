{-# OPTIONS --safe --without-K #-}
-- Weight followed by the binary numeral in coordinate order. Both
-- components are sums of nonnegative weights over the support.
module Coding.WeightLex where

open import Data.Bool.Base using (Bool; false; true; _xor_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base as V using (Vec; []; _∷_; zipWith)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; subst; subst₂; trans; sym)
import Data.Product.Relation.Binary.Lex.NonStrict as Lex
open import Relation.Binary.Bundles using (TotalOrder)
import Coding.BinaryDistance as HD

private
  capacity : ℕ → ℕ
  capacity zero = 1
  capacity (suc n) = capacity n + capacity n

  digit : ℕ → Bool → ℕ
  digit k false = 0
  digit k true = k

-- weightOf accepts one positional weight for each coordinate.
weightOf : ∀ {n} → Vec ℕ n → Vec Bool n → ℕ
weightOf [] [] = 0
weightOf (k ∷ ks) (x ∷ xs) = digit k x + weightOf ks xs

places : ∀ n → Vec ℕ n
places zero = []
places (suc n) = capacity n ∷ places n

value : ∀ {n} → Vec Bool n → ℕ
value {n} = weightOf (places n)

bounded : ∀ {n} (x : Vec Bool n) → value x < capacity n
bounded [] = s≤s z≤n
bounded {suc n} (false ∷ x) = N.<-≤-trans (bounded x) (N.m≤m+n (capacity n) _)
bounded {suc n} (true ∷ x) = N.+-monoʳ-< (capacity n) (bounded x)

injective : ∀ {n} (a b : Vec Bool n) → value a ≡ value b → a ≡ b
injective [] [] _ = refl
injective (false ∷ a) (false ∷ b) h = cong (false ∷_) (injective a b h)
injective {suc n} (true ∷ a) (true ∷ b) h = cong (true ∷_) (injective a b (N.+-cancelˡ-≡ (capacity n) _ _ h))
injective {suc n} (false ∷ a) (true ∷ b) h = ⊥-elim (N.<⇒≢ (N.<-≤-trans (bounded a) (N.m≤m+n (capacity n) (value b))) h)
injective {suc n} (true ∷ a) (false ∷ b) h = ⊥-elim (N.<⇒≢ (N.<-≤-trans (bounded b) (N.m≤m+n (capacity n) (value a))) (sym h))

order = Lex.×-totalOrder N.≤-decTotalOrder N.≤-totalOrder
infix 4 _≼_
_≼_ = TotalOrder._≤_ order

rank : ∀ {n} → Vec Bool n → ℕ × ℕ
rank x = HD.weight false x , value x

weight-order : ∀ {a b} → a ≼ b → proj₁ a ≤ proj₁ b
weight-order (inj₁ (lt , _)) = lt
weight-order (inj₂ (eq , _)) = N.≤-reflexive eq

private
  regroup : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  regroup = solve-∀

  digit-bound : ∀ k a b → digit k (a xor b) ≤ digit k a + digit k b
  digit-bound k false b = N.≤-refl
  digit-bound k true false = N.m≤m+n k 0
  digit-bound k true true = z≤n

xor-bound : ∀ {n} (ks : Vec ℕ n) a b → weightOf ks (zipWith _xor_ a b) ≤ weightOf ks a + weightOf ks b
xor-bound [] [] [] = z≤n
xor-bound (k ∷ ks) (a ∷ as) (b ∷ bs) = subst ((digit k (a xor b) + weightOf ks (zipWith _xor_ as bs)) ≤_) (regroup (digit k a) (digit k b) (weightOf ks as) (weightOf ks bs))
  (N.+-mono-≤ (digit-bound k a b) (xor-bound ks as bs))

-- Splitting a support assigns each set bit to exactly one summand.
data Split : ∀ {n} → Vec Bool n → Vec Bool n → Vec Bool n → Set where
  nil : Split [] [] []
  off : ∀ {n} {a b e : Vec Bool n} → Split a b e → Split (false ∷ a) (false ∷ b) (false ∷ e)
  left : ∀ {n} {a b e : Vec Bool n} → Split a b e → Split (true ∷ a) (false ∷ b) (true ∷ e)
  right : ∀ {n} {a b e : Vec Bool n} → Split a b e → Split (false ∷ a) (true ∷ b) (true ∷ e)

split-sum : ∀ {n a b e} (ks : Vec ℕ n) → Split a b e → weightOf ks a + weightOf ks b ≡ weightOf ks e
split-sum [] nil = refl
split-sum (k ∷ ks) (off p) = split-sum ks p
split-sum (k ∷ ks) (left {a = a} {b} p) = trans (N.+-assoc k (weightOf ks a) (weightOf ks b)) (cong (k +_) (split-sum ks p))
split-sum (k ∷ ks) (right {a = a} {b} p) = trans (N.+-comm (weightOf ks a) (k + weightOf ks b)) (trans
  (N.+-assoc k (weightOf ks b) (weightOf ks a)) (cong (k +_) (trans (N.+-comm (weightOf ks b) (weightOf ks a)) (split-sum ks p))))

ones : ∀ {n} (x : Vec Bool n) → weightOf (V.replicate n 1) x ≡ HD.weight false x
ones [] = refl
ones (false ∷ x) = ones x
ones (true ∷ x) = cong suc (ones x)

-- If a disjoint extension is minimal, removing its added coordinates
-- preserves minimality. An alternative may overlap those coordinates.
strip : ∀ {n a b e} (s : Split {n} a b e) z → rank e ≼ rank (zipWith _xor_ z b) → rank a ≼ rank z
strip {n} {a} {b} {e} s z le = finish (w a N.≟ w z)
  where
  w = HD.weight false
  v = zipWith _xor_ z b
  weight-split : w a + w b ≡ w e
  weight-split = trans (cong₂ _+_ (sym (ones a)) (sym (ones b))) (trans (split-sum (V.replicate n 1) s) (ones e))
  weight-bound : w v ≤ w z + w b
  weight-bound = subst₂ _≤_ (ones v) (cong₂ _+_ (ones z) (ones b)) (xor-bound (V.replicate n 1) z b)
  wa≤wz : w a ≤ w z
  wa≤wz = N.+-cancelʳ-≤ (w b) _ _ (N.≤-trans (N.≤-reflexive weight-split) (N.≤-trans (weight-order le) weight-bound))
  second : ∀ {i j u v} → (i , u) ≼ (j , v) → i ≡ j → u ≤ v
  second (inj₁ (_ , ne)) eq = ⊥-elim (ne eq)
  second (inj₂ (_ , h)) eq = h

  finish : Relation.Nullary.Decidable.Dec (w a ≡ w z) → rank a ≼ rank z
  finish (no ne) = inj₁ (wa≤wz , ne)
  finish (yes eq) = inj₂ (eq , N.+-cancelʳ-≤ (value b) _ _
    (N.≤-trans (N.≤-reflexive (split-sum (places n) s))
      (N.≤-trans (second le (N.≤-antisym (weight-order le) (N.≤-trans weight-bound
        (N.≤-reflexive (trans (cong (_+ w b) (sym eq)) weight-split))))) (xor-bound (places n) z b))))

join : ∀ {n a b e} → Split {n} a b e → zipWith _xor_ a b ≡ e
join nil = refl
join (off p) = cong (false ∷_) (join p)
join (left p) = cong (true ∷_) (join p)
join (right p) = cong (true ∷_) (join p)
