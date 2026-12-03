{-# OPTIONS --safe --without-K #-}
-- Krawtchouk polynomials as the Fourier transform of fixed-weight sets.
--
-- For y ∈ 𝔽₂ⁿ with a ones and b zeros,
--   Σ_{z : |z| = k} (−1)^(y·z) = K_k(a; n),
-- the coefficient of t^k in (1 − t)^a (1 + t)^b (MacWilliams and Sloane,
-- The Theory of Error-Correcting Codes, 1977, Ch. 5, §7). So the uniform
-- distribution on weight-k words has Fourier transform K_k(|y|; n)/C(n, k),
-- which depends on y only through its weight.
--
-- Proof: the generating function Σ_z (−1)^(y·z) t^|z| is the product of
-- (1 + (−1)^(y_i) t) over the coordinates (`character-cons`), and factors
-- of this product commute (`times-comm`).
module Coding.Krawtchouk where

open import Data.Bool.Base using (Bool; true; false; not; if_then_else_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Nat.Combinatorics using (_C_; nCk+nC[k+1]≡[n+1]C[k+1])
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; 1ℤ; -1ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Vec.Functional using (_∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂)
open import Coding.Binary using (Word; dot)
import Data.Fin.Base as Fin

-- Sum over all words, splitting on the first coordinate.
total : ∀ n → (Word n → ℤ) → ℤ
total zero f = f (λ ())
total (suc n) f = total n (λ z → f (false ∷ z)) ℤ.+ total n (λ z → f (true ∷ z))

ones zeros : ∀ {n} → Word n → ℕ
ones {zero} z = 0
ones {suc n} z = (if z Fin.zero then 1 else 0) ℕ.+ ones (λ i → z (Fin.suc i))
zeros {zero} z = 0
zeros {suc n} z = (if z Fin.zero then 0 else 1) ℕ.+ zeros (λ i → z (Fin.suc i))

-- (−1)^b.
ε : Bool → ℤ
ε false = 1ℤ
ε true = -1ℤ

-- Σ_{|z| = k} (−1)^(y·z).
character : ∀ {n} → Word n → ℕ → ℤ
character {n} y k = total n (λ z → if ones z ≡ᵇ k then ε (dot y z) else 0ℤ)

-- Coefficient sequences and multiplication by 1 + (−1)^b t.
Series : Set
Series = ℕ → ℤ

times : Bool → Series → Series
times b a zero = a zero
times b a (suc k) = a (suc k) ℤ.+ ε b ℤ.* a k

-- Coefficients of (1 − t)^a (1 + t)^b.
krawtchouk : ℕ → ℕ → Series
krawtchouk zero zero zero = 1ℤ
krawtchouk zero zero (suc k) = 0ℤ
krawtchouk zero (suc b) = times false (krawtchouk zero b)
krawtchouk (suc a) b = times true (krawtchouk a b)

------------------------------------------------------------------------
-- Laws.

private
  total-cong : ∀ n {f g} → (∀ z → f z ≡ g z) → total n f ≡ total n g
  total-cong zero f≡g = f≡g _
  total-cong (suc n) f≡g = cong₂ ℤ._+_ (total-cong n (λ z → f≡g _)) (total-cong n (λ z → f≡g _))

  total-scale : ∀ n c f → total n (λ z → c ℤ.* f z) ≡ c ℤ.* total n f
  total-scale zero c f = refl
  total-scale (suc n) c f = trans (cong₂ ℤ._+_ (total-scale n c _) (total-scale n c _))
    (sym (ZP.*-distribˡ-+ c (total n (λ z → f (false ∷ z))) (total n (λ z → f (true ∷ z)))))

  total-zero : ∀ n → total n (λ _ → 0ℤ) ≡ 0ℤ
  total-zero zero = refl
  total-zero (suc n) = cong₂ ℤ._+_ (total-zero n) (total-zero n)

  ε-xor : ∀ b d → ε (b Coding.Binary.xor d) ≡ ε b ℤ.* ε d
  ε-xor false false = refl
  ε-xor false true = refl
  ε-xor true false = refl
  ε-xor true true = refl

  scale-if : ∀ c (p : Bool) v → (if p then c ℤ.* v else 0ℤ) ≡ c ℤ.* (if p then v else 0ℤ)
  scale-if c false v = sym (ZP.*-zeroʳ c)
  scale-if c true v = refl

private
  -- Both cases share one proof once b ∧ false and b ∧ true compute.
  cons-case : ∀ {n} b (y : Word n) k →
    total n (λ z → if ones z ≡ᵇ k then ε (dot y z) else 0ℤ)
      ℤ.+ total n (λ z → if suc (ones z) ≡ᵇ k then ε (b Coding.Binary.xor dot y z) else 0ℤ)
    ≡ times b (character y) k
  cons-case {n} b y zero = trans (cong (λ x → character y zero ℤ.+ x) (total-zero n)) (ZP.+-identityʳ _)
  cons-case {n} b y (suc k) = cong (λ x → character y (suc k) ℤ.+ x)
    (trans (total-cong n (λ z → trans (cong (λ e → if ones z ≡ᵇ k then e else 0ℤ) (ε-xor b (dot y z)))
                                      (scale-if (ε b) (ones z ≡ᵇ k) (ε (dot y z)))))
           (total-scale n (ε b) _))

character-cons : ∀ {n} b (y : Word n) k → character (b ∷ y) k ≡ times b (character y) k
character-cons false y k = cons-case false y k
character-cons true y k = cons-case true y k

-- Multiplications by linear factors commute.
times-comm : ∀ b c a k → times b (times c a) k ≡ times c (times b a) k
times-comm b c a zero = refl
times-comm b c a (suc zero) = solve 4 (λ a₁ a₀ x y → (a₁ :+ y :* a₀) :+ x :* a₀ := (a₁ :+ x :* a₀) :+ y :* a₀)
  refl (a 1) (a 0) (ε b) (ε c)
  where open +-*-Solver
times-comm b c a (suc (suc k)) = solve 5 (λ a₂ a₁ a₀ x y →
    (a₂ :+ y :* a₁) :+ x :* (a₁ :+ y :* a₀) := (a₂ :+ x :* a₁) :+ y :* (a₁ :+ x :* a₀))
  refl (a (suc (suc k))) (a (suc k)) (a k) (ε b) (ε c)
  where open +-*-Solver

times-cong : ∀ b {a a′ : Series} → (∀ k → a k ≡ a′ k) → ∀ k → times b a k ≡ times b a′ k
times-cong b a≡ zero = a≡ zero
times-cong b a≡ (suc k) = cong₂ ℤ._+_ (a≡ (suc k)) (cong (λ x → ε b ℤ.* x) (a≡ k))

krawtchouk-zeros : ∀ a b k → krawtchouk a (suc b) k ≡ times false (krawtchouk a b) k
krawtchouk-zeros zero b k = refl
krawtchouk-zeros (suc a) b k = trans (times-cong true (krawtchouk-zeros a b) k) (times-comm true false (krawtchouk a b) k)

-- The Fourier characterization.
character-krawtchouk : ∀ {n} (y : Word n) k → character y k ≡ krawtchouk (ones y) (zeros y) k
cons-krawtchouk : ∀ {n} b (y : Word n) k → character (b ∷ y) k ≡ krawtchouk (ones (b ∷ y)) (zeros (b ∷ y)) k

character-krawtchouk {zero} y zero = refl
character-krawtchouk {zero} y (suc k) = refl
character-krawtchouk {suc n} y k = cons-krawtchouk (y Fin.zero) (λ i → y (Fin.suc i)) k

cons-krawtchouk true y k = trans (character-cons true y k) (times-cong true (character-krawtchouk y) k)
cons-krawtchouk false y k = trans (character-cons false y k)
  (trans (times-cong false (character-krawtchouk y) k) (sym (krawtchouk-zeros (ones y) (zeros y) k)))

-- At y = 0 the sum counts weight-k words: K_k(0; b) = C(b, k). Dividing
-- by it normalizes the transform of the uniform weight-k distribution.
krawtchouk-binomial : ∀ b k → krawtchouk zero b k ≡ + (b C k)
krawtchouk-binomial zero zero = refl
krawtchouk-binomial zero (suc k) = refl
krawtchouk-binomial (suc b) zero = krawtchouk-binomial b zero
krawtchouk-binomial (suc b) (suc k) =
  trans (cong₂ ℤ._+_ (krawtchouk-binomial b (suc k)) (trans (ZP.*-identityˡ _) (krawtchouk-binomial b k)))
    (trans (ZP.+-comm (+ (b C suc k)) (+ (b C k))) (cong +_ (nCk+nC[k+1]≡[n+1]C[k+1] b k)))

-- n = 4, k = 2: K₂ takes the values 6, 0, −2, 0, 6 at weights 0, …, 4,
-- matching Σⱼ (−1)ʲ C(a, j) C(4 − a, 2 − j).
private
  module Example where
    open import Data.List.Base as L using (List; map)
    import Data.Integer.Base as Z

    weights : List ℤ
    weights = map (λ a → krawtchouk a (4 ℕ.∸ a) 2) (0 L.∷ 1 L.∷ 2 L.∷ 3 L.∷ 4 L.∷ L.[])

    values : weights ≡ (+ 6 L.∷ + 0 L.∷ Z.- (+ 2) L.∷ + 0 L.∷ + 6 L.∷ L.[])
    values = refl

    -- The defining sum over all 16 words, at y = 1100.
    y : Word 4
    y = true ∷ true ∷ false ∷ false ∷ (λ ())

    direct : character y 2 ≡ Z.- (+ 2)
    direct = refl
