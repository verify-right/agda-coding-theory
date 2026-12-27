{-# OPTIONS --safe --without-K #-}
-- Binary Reed–Muller codes by the Plotkin (u | u + v) construction, and
-- their minimum distance.
--
-- RM r m is a set of words of length 2ᵐ (`L m`), defined recursively:
--   * RM 0 m = {0…0, 1…1} (repetition code);
--   * RM (r + 1) 0 = all words of length 1;
--   * RM (r + 1) (m + 1) = {u ++ (u ⊕ v) | u ∈ RM (r + 1) m, v ∈ RM r m}.
-- Every nonzero word of RM r m has weight at least 2^(m − r)
-- (`minimum-weight`). The codes are closed under ⊕ (`linear`), so distinct
-- codewords are at distance at least 2^(m − r) (`minimum-distance`). Proof: wt(u ++ (u ⊕ v)) = wt u + wt (u ⊕ v), which
-- is 2 wt u when v = 0 and at least wt v otherwise (`plotkin-weight`).
-- Provenance: the minimum distance of Reed–Muller codes appears in
--   google-deepmind/formal-papers e40841e338ca701766205118b02a9f4339ceef94
--   (removed in 658b2fb),
--   PaperLib/InformationTheory/Coding/ReedMuller/MinimumDistance.lean,
--   `reedMullerMinDistFormula_totalDegree_le_hammingNorm`, for q-ary codes
--   defined by polynomial evaluation. This module is a related binary
--   result with the recursive definition; the equivalence with the
--   evaluation definition (binary case) is `Codes.ReedMullerEvaluation`.
-- Reference: MacWilliams–Sloane, The Theory of Error-Correcting Codes,
-- Ch. 13 §3, Theorem 2 (the (u | u + v) form) and Ch. 13 §4, Theorem 3.
module Codes.ReedMuller where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base
open import Data.Nat.Properties
open import Data.Vec.Base using (Vec; []; _∷_; _++_; replicate)
open import Relation.Binary.PropositionalEquality
open import Bits.Xor using (Bits; _⊕_; zeros; ⊕-identityʳ; ⊕-identityˡ; ⊕-self; ⊕-assoc; ⊕-comm)
open import Data.Vec.Properties using (zipWith-++)
open import Relation.Nullary using (¬_)

weight : ∀ {n} → Bits n → ℕ
weight [] = 0
weight (true ∷ w) = suc (weight w)
weight (false ∷ w) = weight w

weight-++ : ∀ {m n} (u : Bits m) (v : Bits n) → weight (u ++ v) ≡ weight u + weight v
weight-++ [] v = refl
weight-++ (true ∷ u) v = cong suc (weight-++ u v)
weight-++ (false ∷ u) v = weight-++ u v

weight-zero : ∀ {n} (v : Bits n) → weight v ≡ 0 → v ≡ zeros
weight-zero [] _ = refl
weight-zero (false ∷ v) e = cong (false ∷_) (weight-zero v e)

-- wt v ≤ wt u + wt (u ⊕ v).
weight-⊕ : ∀ {n} (u v : Bits n) → weight v ≤ weight u + weight (u ⊕ v)
weight-⊕ [] [] = z≤n
weight-⊕ (false ∷ u) (false ∷ v) = weight-⊕ u v
weight-⊕ (false ∷ u) (true ∷ v) = ≤-trans (s≤s (weight-⊕ u v)) (≤-reflexive (sym (+-suc (weight u) _)))
weight-⊕ (true ∷ u) (false ∷ v) = ≤-trans (weight-⊕ u v) (≤-trans (+-monoʳ-≤ (weight u) (n≤1+n _)) (n≤1+n _))
weight-⊕ (true ∷ u) (true ∷ v) = s≤s (weight-⊕ u v)

------------------------------------------------------------------------
-- The codes

L : ℕ → ℕ
L zero = 1
L (suc m) = L m + L m

L-pow : ∀ m → L m ≡ 2 ^ m
L-pow zero = refl
L-pow (suc m) = trans (cong₂ _+_ (L-pow m) (L-pow m)) (cong (2 ^ m +_) (sym (+-identityʳ (2 ^ m))))

ones : ∀ {n} → Bits n
ones = replicate _ true

weight-ones : ∀ n → weight (ones {n}) ≡ n
weight-ones zero = refl
weight-ones (suc n) = cong suc (weight-ones n)

data RM : ℕ → (m : ℕ) → Bits (L m) → Set where
  repetition-zero : ∀ {m} → RM 0 m zeros
  repetition-ones : ∀ {m} → RM 0 m ones
  full : ∀ {r} (w : Bits 1) → RM (suc r) 0 w
  plotkin : ∀ {r m u v} → RM (suc r) m u → RM r m v → RM (suc r) (suc m) (u ++ (u ⊕ v))

------------------------------------------------------------------------
-- Minimum weight

private
  pow-step : ∀ m r → 2 ^ (m ∸ r) ≤ 2 * 2 ^ (m ∸ suc r)
  pow-step zero zero = s≤s z≤n
  pow-step zero (suc r) = s≤s z≤n
  pow-step (suc m) zero = ≤-refl
  pow-step (suc m) (suc r) = pow-step m r

plotkin-weight : ∀ {n} (u v : Bits n) → weight (u ++ (u ⊕ v)) ≡ weight u + weight (u ⊕ v)
plotkin-weight u v = weight-++ u (u ⊕ v)

minimum-weight : ∀ {r m w} → RM r m w → 0 < weight w → 2 ^ (m ∸ r) ≤ weight w
minimum-weight {m = m} repetition-zero pos = ⊥-elim (<-irrefl (sym (zero-weight m)) pos)
  where
  zero-weight : ∀ m → weight (zeros {L m}) ≡ 0
  zero-weight m = z (L m)
    where
    z : ∀ n → weight (zeros {n}) ≡ 0
    z zero = refl
    z (suc n) = z n
minimum-weight {m = m} repetition-ones pos = ≤-reflexive (sym (trans (weight-ones (L m)) (L-pow m)))
minimum-weight (full w) pos = pos
minimum-weight {suc r} {suc m} (plotkin {u = u} {v} cu cv) pos with weight v in wv
... | zero = begin
    2 ^ (m ∸ r)                       ≤⟨ pow-step m r ⟩
    2 * 2 ^ (m ∸ suc r)               ≤⟨ *-monoʳ-≤ 2 (minimum-weight cu u-pos) ⟩
    2 * weight u                      ≡⟨ cong (weight u +_) (+-identityʳ (weight u)) ⟩
    weight u + weight u               ≡⟨ cong (λ t → weight u + weight t) (sym u⊕v≡u) ⟩
    weight u + weight (u ⊕ v)         ≡⟨ sym (plotkin-weight u v) ⟩
    weight (u ++ (u ⊕ v))  ∎
  where
  open ≤-Reasoning
  u⊕v≡u : u ⊕ v ≡ u
  u⊕v≡u = trans (cong (u ⊕_) (weight-zero v wv)) (⊕-identityʳ u)
  u-pos : 0 < weight u
  u-pos with weight u in wu
  ... | suc _ = s≤s z≤n
  ... | zero = ⊥-elim (<-irrefl (sym (trans (plotkin-weight u v) (trans (cong (λ t → weight u + weight t) u⊕v≡u)
                 (trans (cong₂ _+_ wu wu) refl)))) pos)
... | suc k = begin
    2 ^ (m ∸ r)                       ≤⟨ minimum-weight cv (subst (0 <_) (sym wv) (s≤s z≤n)) ⟩
    weight v                          ≤⟨ weight-⊕ u v ⟩
    weight u + weight (u ⊕ v)         ≡⟨ sym (plotkin-weight u v) ⟩
    weight (u ++ (u ⊕ v))  ∎
  where open ≤-Reasoning

------------------------------------------------------------------------
-- Linearity and minimum distance

private
  ones-⊕-ones : ∀ {n} → ones {n} ⊕ ones ≡ zeros
  ones-⊕-ones = ⊕-self ones

  -- (u ⊕ v) ⊕ (u′ ⊕ v′) = (u ⊕ u′) ⊕ (v ⊕ v′).
  swap-middle : ∀ {n} (u v u′ v′ : Bits n) → (u ⊕ v) ⊕ (u′ ⊕ v′) ≡ (u ⊕ u′) ⊕ (v ⊕ v′)
  swap-middle u v u′ v′ = begin
    (u ⊕ v) ⊕ (u′ ⊕ v′)    ≡⟨ ⊕-assoc u v _ ⟩
    u ⊕ (v ⊕ (u′ ⊕ v′))    ≡⟨ cong (u ⊕_) (sym (⊕-assoc v u′ v′)) ⟩
    u ⊕ ((v ⊕ u′) ⊕ v′)    ≡⟨ cong (λ t → u ⊕ (t ⊕ v′)) (⊕-comm v u′) ⟩
    u ⊕ ((u′ ⊕ v) ⊕ v′)    ≡⟨ cong (u ⊕_) (⊕-assoc u′ v v′) ⟩
    u ⊕ (u′ ⊕ (v ⊕ v′))    ≡⟨ sym (⊕-assoc u u′ _) ⟩
    (u ⊕ u′) ⊕ (v ⊕ v′)    ∎
    where open ≡-Reasoning

linear : ∀ {r m a b} → RM r m a → RM r m b → RM r m (a ⊕ b)
linear repetition-zero repetition-zero = subst (RM 0 _) (sym (⊕-self zeros)) repetition-zero
linear repetition-zero repetition-ones = subst (RM 0 _) (sym (⊕-identityˡ ones)) repetition-ones
linear repetition-ones repetition-zero = subst (RM 0 _) (sym (⊕-identityʳ ones)) repetition-ones
linear repetition-ones repetition-ones = subst (RM 0 _) (sym ones-⊕-ones) repetition-zero
linear (full a) (full b) = full (a ⊕ b)
linear (plotkin {u = u} {v} cu cv) (plotkin {u = u′} {v′} cu′ cv′) =
  subst (RM _ _) (sym (trans (zipWith-++ _ u (u ⊕ v) u′ (u′ ⊕ v′)) (cong ((u ⊕ u′) ++_) (swap-middle u v u′ v′))))
    (plotkin (linear cu cu′) (linear cv cv′))

dist : ∀ {n} → Bits n → Bits n → ℕ
dist a b = weight (a ⊕ b)

private
  ⊕-zero⇒≡ : ∀ {n} (a b : Bits n) → a ⊕ b ≡ zeros → a ≡ b
  ⊕-zero⇒≡ [] [] _ = refl
  ⊕-zero⇒≡ (false ∷ a) (false ∷ b) e = cong (false ∷_) (⊕-zero⇒≡ a b (cong tail′ e))
    where tail′ : ∀ {n} → Bits (suc n) → Bits n
          tail′ (_ ∷ x) = x
  ⊕-zero⇒≡ (true ∷ a) (true ∷ b) e = cong (true ∷_) (⊕-zero⇒≡ a b (cong tail′ e))
    where tail′ : ∀ {n} → Bits (suc n) → Bits n
          tail′ (_ ∷ x) = x
  ⊕-zero⇒≡ (false ∷ a) (true ∷ b) ()
  ⊕-zero⇒≡ (true ∷ a) (false ∷ b) ()

minimum-distance : ∀ {r m a b} → RM r m a → RM r m b → ¬ a ≡ b → 2 ^ (m ∸ r) ≤ dist a b
minimum-distance {r} {m} {a} {b} ca cb a≢b with weight (a ⊕ b) in w
... | zero = ⊥-elim (a≢b (⊕-zero⇒≡ a b (weight-zero (a ⊕ b) w)))
... | suc k = subst (2 ^ (m ∸ r) ≤_) w (minimum-weight (linear ca cb) (subst (0 <_) (sym w) (s≤s z≤n)))
