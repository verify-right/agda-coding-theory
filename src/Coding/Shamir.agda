{-# OPTIONS --safe --without-K #-}
-- Shamir secret sharing (Shamir, "How to share a secret", CACM 22(11),
-- 1979, https://doi.org/10.1145/359168.359176) over a commutative ring.
--
-- The dealer hides the secret s as the constant coefficient of a random
-- polynomial s + a₁X + … + a_k X^k and hands out its values at nonzero,
-- pairwise distinct nodes. As in `Polynomial.Newton`, the ring need not
-- be a field: the inverses of node differences (and of the nodes, for
-- privacy) are supplied as data.
--
--   * `reconstruct-correct`: k + 1 shares determine s.
--   * `share-+`, `reconstruct-+`: sharing and reconstruction are linear.
--   * `simulate-shares`, `simulate-unique`: for every secret s, the map
--     (a₁, …, a_k) ↦ (shares at k nodes) is a bijection with explicit
--     inverse `simulate s`. So, for uniform coefficients over a finite
--     ring, the k shares are uniform whatever s is (perfect privacy);
--     the example counts this for ℤ/7.
--
-- All statements reuse Newton interpolation: `at-nodes` (the interpolant
-- takes the given values) and `recover` (interpolation inverts evaluation).
open import Algebra.Bundles using (CommutativeRing)
module Coding.Shamir {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; zipWith)
open import Polynomial.Newton R using (Units; interpolate; at-nodes; recover; eval; eval-cong; _≈ᵖ_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as Add

-- Shares of secret s with random coefficients a at the nodes xs.
share : ∀ {k m} → Carrier → Vec Carrier k → Vec Carrier m → Fin m → Carrier
share s a xs i = eval (s ∷ a) (lookup xs i)

-- The constant coefficient of the interpolant through k + 1 shares.
reconstruct : ∀ {k} (xs : Vec Carrier (suc k)) → Units xs → (Fin (suc k) → Carrier) → Carrier
reconstruct xs units y = lookup (interpolate xs units y) F.zero

reconstruct-correct : ∀ {k} (xs : Vec Carrier (suc k)) (units : Units xs) s (a : Vec Carrier k) →
  reconstruct xs units (share s a xs) ≈ s
reconstruct-correct xs units s a = recover xs units (share s a xs) (s ∷ a) (λ _ → refl) F.zero

------------------------------------------------------------------------
-- Linearity.

private
  eval-+ : ∀ {n} (p q : Vec Carrier n) x → eval (zipWith _+_ p q) x ≈ eval p x + eval q x
  eval-+ [] [] x = sym (+-identityʳ 0#)
  eval-+ (a ∷ p) (b ∷ q) x = trans (+-cong refl (trans (*-cong refl (eval-+ p q x)) (distribˡ x (eval p x) (eval q x))))
    (Add.medial a b (x * eval p x) (x * eval q x))

share-+ : ∀ {k m} s s′ (a a′ : Vec Carrier k) (xs : Vec Carrier m) i →
  share (s + s′) (zipWith _+_ a a′) xs i ≈ share s a xs i + share s′ a′ xs i
share-+ s s′ a a′ xs i = eval-+ (s ∷ a) (s′ ∷ a′) (lookup xs i)

reconstruct-+ : ∀ {k} (xs : Vec Carrier (suc k)) (units : Units xs) y y′ →
  reconstruct xs units (λ i → y i + y′ i) ≈ reconstruct xs units y + reconstruct xs units y′
reconstruct-+ xs units y y′ =
  trans (recover xs units (λ i → y i + y′ i) (zipWith _+_ p p′) values F.zero) (head-+ p p′)
  where
  p = interpolate xs units y
  p′ = interpolate xs units y′
  values : ∀ i → y i + y′ i ≈ eval (zipWith _+_ p p′) (lookup xs i)
  values i = sym (trans (eval-+ p p′ (lookup xs i)) (+-cong (at-nodes xs units y i) (at-nodes xs units y′ i)))
  head-+ : ∀ {n} (u v : Vec Carrier (suc n)) → lookup (zipWith _+_ u v) F.zero ≈ lookup u F.zero + lookup v F.zero
  head-+ (a ∷ u) (b ∷ v) = refl

------------------------------------------------------------------------
-- Privacy: k shares are a bijective image of the k random coefficients.

-- Values s at node 0 and y at the share nodes.
_◂_ : ∀ {k} → Carrier → (Fin k → Carrier) → Fin (suc k) → Carrier
(s ◂ y) F.zero = s
(s ◂ y) (F.suc i) = y i

private
  tail : ∀ {n} → Vec Carrier (suc n) → Vec Carrier n
  tail (_ ∷ v) = v

  first : ∀ {n} → Vec Carrier (suc n) → Carrier
  first (a ∷ _) = a

  -- p(0) is the constant coefficient.
  eval-zero : ∀ {n} (p : Vec Carrier (suc n)) → eval p 0# ≈ first p
  eval-zero (a ∷ p) = trans (+-cong refl (zeroˡ (eval p 0#))) (+-identityʳ a)

  lookup-tail : ∀ {n} (p : Vec Carrier (suc n)) i → lookup (tail p) i ≡ lookup p (F.suc i)
  lookup-tail (a ∷ p) i = P.refl

  split : ∀ {n} (p : Vec Carrier (suc n)) x → eval p x ≈ first p + x * eval (tail p) x
  split (a ∷ p) x = refl

-- The coefficients that make the shares equal y, given the secret s.
simulate : ∀ {k} (xs : Vec Carrier k) → Units (0# ∷ xs) → Carrier → (Fin k → Carrier) → Vec Carrier k
simulate xs units s y = tail (interpolate (0# ∷ xs) units (s ◂ y))

simulate-shares : ∀ {k} (xs : Vec Carrier k) (units : Units (0# ∷ xs)) s y i →
  share s (simulate xs units s y) xs i ≈ y i
simulate-shares xs units s y i =
  trans (+-cong (sym (trans (sym (eval-zero p)) (at-nodes (0# ∷ xs) units (s ◂ y) F.zero))) refl)
    (trans (sym (split p (lookup xs i))) (at-nodes (0# ∷ xs) units (s ◂ y) (F.suc i)))
  where
  p = interpolate (0# ∷ xs) units (s ◂ y)

-- Any coefficients producing the shares y are those of `simulate`.
simulate-unique : ∀ {k} (xs : Vec Carrier k) (units : Units (0# ∷ xs)) s (a : Vec Carrier k) y →
  (∀ i → share s a xs i ≈ y i) → simulate xs units s y ≈ᵖ a
simulate-unique xs units s a y h i = trans (reflexive (lookup-tail (interpolate (0# ∷ xs) units (s ◂ y)) i))
  (recover (0# ∷ xs) units (s ◂ y) (s ∷ a) values (F.suc i))
  where
  values : ∀ j → (s ◂ y) j ≈ eval (s ∷ a) (lookup (0# ∷ xs) j)
  values F.zero = sym (eval-zero (s ∷ a))
  values (F.suc j) = sym (h j)
