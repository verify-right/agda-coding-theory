{-# OPTIONS --safe --without-K #-}
-- Covering codes by syndrome leaders.
--
-- A covering certificate of radius R for the code C = ker H is a leader
-- for every syndrome: H(leader s) = s and |leader s| ≤ R (`Covering`).
-- Then quantize v = v ⊕ leader(Hv) lies in C (`quantize-code`) and differs
-- from v exactly by leader(Hv) (`residual`), so dist(v, C) ≤ R
-- (`quantize-close`). No decoder, uniqueness or probability is needed.
-- Generalizes HARE (ePrint 2026/544, https://eprint.iacr.org/2026/544),
-- Definition 9, Algorithm 2 and Theorem 3, from the KR code to any binary
-- linear code. `check` decides a certificate by evaluating it on all 2^m
-- syndromes (`certified`).
module Coding.Covering where

open import Data.Bool.Base using (Bool; true; false; _∧_; T)
open import Data.Bool.Properties using (xor-same)
import Data.Bool.Properties as B
open import Relation.Nullary.Decidable using (does; yes; no)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _≤ᵇ_)
open import Data.Nat.Properties using (≤ᵇ⇒≤; ≤⇒≤ᵇ)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂; subst)
open import Function.Bundles using (Equivalence)
open import Coding.Binary using (Word; Matrix; apply; _⊞_; _≐_; Kernel; dot-add; _xor_)
open import Probability.FixedWeight using (weight; weight-cong)

record Covering {m n} (H : Matrix m n) (R : ℕ) : Set where
  field
    leader : Word m → Word n
    leader-syndrome : ∀ s → apply H (leader s) ≐ s
    leader-weight : ∀ s → weight (leader s) ≤ R

  quantize : Word n → Word n
  quantize v = v ⊞ leader (apply H v)

  quantize-code : ∀ v → Kernel H (quantize v)
  quantize-code v i = trans (dot-add (H i) v (leader (apply H v)))
    (trans (cong (apply H v i xor_) (leader-syndrome (apply H v) i)) (xor-same (apply H v i)))

  residual : ∀ v → (v ⊞ quantize v) ≐ leader (apply H v)
  residual v i with v i
  ... | false = refl
  ... | true with leader (apply H v) i
  ...   | false = refl
  ...   | true = refl

  quantize-close : ∀ v → weight (v ⊞ quantize v) ≤ R
  quantize-close v = subst (_≤ R) (sym (weight-cong (residual v))) (leader-weight (apply H v))

------------------------------------------------------------------------
-- Executable certificates.

private
  T-∧′ : ∀ {a b} → T (a ∧ b) → T a × T b
  T-∧′ {true} {true} _ = _ , _

-- f holds on every vector of length m.
everywhere : ∀ m → (Vec Bool m → Bool) → Bool
everywhere zero f = f []
everywhere (suc m) f = everywhere m (λ v → f (false ∷ v)) ∧ everywhere m (λ v → f (true ∷ v))

everywhere-sound : ∀ m f → T (everywhere m f) → ∀ v → T (f v)
everywhere-sound zero f t [] = t
everywhere-sound (suc m) f t (false ∷ v) = everywhere-sound m _ (proj₁ (T-∧′ t)) v
everywhere-sound (suc m) f t (true ∷ v) = everywhere-sound m _ (proj₂ (T-∧′ t)) v

-- Boolean equality of words.
same : ∀ {m} → Word m → Word m → Bool
same {zero} a b = true
same {suc m} a b = does (a F.zero B.≟ b F.zero) ∧ same (λ i → a (F.suc i)) (λ i → b (F.suc i))

same-sound : ∀ {m} (a b : Word m) → T (same a b) → a ≐ b
same-sound {suc m} a b t F.zero with a F.zero B.≟ b F.zero
... | yes e = e
same-sound {suc m} a b t (F.suc i) with a F.zero B.≟ b F.zero
... | yes _ = same-sound (λ i → a (F.suc i)) (λ i → b (F.suc i)) t i

-- The certificate check on one syndrome, and on all of them.
valid : ∀ {m n} (H : Matrix m n) (R : ℕ) → (Vec Bool m → Word n) → Vec Bool m → Bool
valid H R leader s = same (apply H (leader s)) (lookup s) ∧ (weight (leader s) ≤ᵇ R)

check : ∀ {m n} (H : Matrix m n) (R : ℕ) → (Vec Bool m → Word n) → Bool
check {m} H R leader = everywhere m (valid H R leader)

-- The check accepts every valid certificate, so `check ≡ true` can also be
-- proved without evaluating it.
private
  everywhere-complete : ∀ m f → (∀ v → f v ≡ true) → everywhere m f ≡ true
  everywhere-complete zero f h = h []
  everywhere-complete (suc m) f h
    rewrite everywhere-complete m (λ v → f (false ∷ v)) (λ v → h (false ∷ v)) =
    everywhere-complete m (λ v → f (true ∷ v)) (λ v → h (true ∷ v))

  same-complete : ∀ {m} (a b : Word m) → a ≐ b → same a b ≡ true
  same-complete {zero} a b e = refl
  same-complete {suc m} a b e with a F.zero B.≟ b F.zero
  ... | yes _ = same-complete (λ i → a (F.suc i)) (λ i → b (F.suc i)) (λ i → e (F.suc i))
  ... | no ne with () ← ne (e F.zero)

complete : ∀ {m n} (H : Matrix m n) R (leader : Vec Bool m → Word n) →
  (∀ s → apply H (leader s) ≐ lookup s) → (∀ s → weight (leader s) ≤ R) → check H R leader ≡ true
complete {m} H R leader syn wt = everywhere-complete m (valid H R leader) λ s →
  cong₂ _∧_ (same-complete _ _ (syn s)) (Equivalence.to B.T-≡ (≤⇒≤ᵇ (wt s)))

certified : ∀ {m n} (H : Matrix m n) R (leader : Vec Bool m → Word n) → T (check H R leader) → Covering H R
certified {m} H R leader t = record
  { leader = λ s → leader (tabulate s)
  ; leader-syndrome = λ s i → trans (same-sound _ _ (proj₁ (split s)) i) (lookup∘tabulate s i)
  ; leader-weight = λ s → ≤ᵇ⇒≤ _ R (proj₂ (split s))
  }
  where
  split : ∀ s → _
  split s = T-∧′ (everywhere-sound m (valid H R leader) t (tabulate s))
