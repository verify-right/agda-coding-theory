{-# OPTIONS --safe --without-K #-}
-- Coset weight enumerators of a binary linear map, by Fourier inversion.
--
-- For A : 𝔽₂ⁿ → 𝔽₂ᵏ (a k × n matrix), y ∈ 𝔽₂ᵏ and a weight w, let
--   N(A, y, w) = #{x ∈ 𝔽₂ⁿ : |x| = w, A·x = y}   (`fibre`).
-- Then (`coset-krawtchouk`)
--   2ᵏ·N(A, y, w) = Σ_{u ∈ 𝔽₂ᵏ} (−1)^(u·y) · K_w(|Aᵀu|; n),
-- where K_w(j; n) is the coefficient of zʷ in (1 − z)ʲ (1 + z)ⁿ⁻ʲ
-- (`Coding.Krawtchouk.krawtchouk`). Over coefficient sequences this is
-- the division-free polynomial identity
--   2ᵏ Σ_w N(A, y, w) zʷ = Σ_u (−1)^(u·y) (1 + z)^(n − |Aᵀu|) (1 − z)^|Aᵀu|.
-- With A a parity-check matrix and y = 0 it is the MacWilliams identity
-- for the dual code (MacWilliams and Sloane, The Theory of
-- Error-Correcting Codes, 1977, Ch. 5, Thm. 1), stated in Krawtchouk form.
--
-- Proof: the Fourier transform of the weight-w shell is K_w(|·|; n)
-- (`Coding.Krawtchouk.character-krawtchouk`); u·(A·x) = (Aᵀu)·x
-- (`Coding.Binary.adjoint`); and Σ_u (−1)^(u·v) is 2ᵏ at v = 0 and 0
-- otherwise (`orthogonality`).
--
-- Dividing by C(n, w) gives the exact law of A·x for x uniform of weight
-- w: Pr[A·x = y] = N(A, y, w)/C(n, w), with Σ_y N(A, y, w) = C(n, w)
-- (`normalization`).
module Coding.CosetEnumerator where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≡ᵇ_; _^_)
open import Data.Nat.Combinatorics using (_C_)
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; 1ℤ; -1ℤ; _+_; _*_; _≤_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base as F using (Fin)
open import Data.List.Base as List using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Coding.Binary using (Word; Matrix; dot; apply; tr; _⊞_; adjoint; dot-add; dot-comm; dot-cong; _xor_)
open import Coding.Krawtchouk
  using (total; ε; character; krawtchouk; character-krawtchouk; krawtchouk-binomial; total-cong; total-scale; total-zero; ε-xor; scale-if; total-vectors; listSum)
open import Probability.FixedWeight using (weight; zeros; cons; tail; vectors; count; weight-cong)

-- [v = 0].
null : ∀ {k} → Word k → Bool
null v = weight v ≡ᵇ 0

-- #{x : |x| = w, A·x = y}.
fibre : ∀ {k n} → Matrix k n → Word k → ℕ → ℕ
fibre {n = n} A y w = count (λ x → (weight x ≡ᵇ w) ∧ null (y ⊞ apply A x)) (vectors n)

------------------------------------------------------------------------
-- `null` decides v = 0.

null-sound : ∀ {k} (v : Word k) → null v ≡ true → ∀ i → v i ≡ false
null-sound {suc k} v e = go (v F.zero) refl e
  where
  go : ∀ b → v F.zero ≡ b → (((if b then 1 else 0) ℕ.+ weight (tail v)) ≡ᵇ 0) ≡ true → ∀ i → v i ≡ false
  go false eq e F.zero = eq
  go false eq e (F.suc i) = null-sound (tail v) e i
  go true eq ()

private
  weight-false : ∀ {n} (v : Word n) → (∀ i → v i ≡ false) → weight v ≡ 0
  weight-false {zero} v e = refl
  weight-false {suc n} v e = trans (cong (λ b → (if b then 1 else 0) ℕ.+ weight (tail v)) (e F.zero)) (weight-false (tail v) (λ i → e (F.suc i)))

null-complete : ∀ {k} (v : Word k) → (∀ i → v i ≡ false) → null v ≡ true
null-complete v e = cong (_≡ᵇ 0) (weight-false v e)

-- null (y ⊞ v) holds exactly when v = y.
xor-null : ∀ a b → (a xor b) ≡ false → b ≡ a
xor-null false false e = refl
xor-null true true e = refl

------------------------------------------------------------------------
-- Sums over 𝔽₂ᵏ.

total-add : ∀ n (f g : Word n → ℤ) → total n (λ x → f x + g x) ≡ total n f + total n g
total-add zero f g = refl
total-add (suc n) f g = trans (cong₂ _+_ (total-add n (λ z → f (cons false z)) (λ z → g (cons false z))) (total-add n (λ z → f (cons true z)) (λ z → g (cons true z))))
  (swap4 (total n (λ z → f (cons false z))) (total n (λ z → g (cons false z))) (total n (λ z → f (cons true z))) (total n (λ z → g (cons true z))))
  where
  swap4 : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap4 = solve-∀

total-swap : ∀ k n (f : Word k → Word n → ℤ) → total k (λ u → total n (f u)) ≡ total n (λ x → total k (λ u → f u x))
total-swap zero n f = refl
total-swap (suc k) n f = trans (cong₂ _+_ (total-swap k n _) (total-swap k n _)) (sym (total-add n _ _))

total-if : ∀ k (p : Bool) (g : Word k → ℤ) → total k (λ u → if p then g u else 0ℤ) ≡ (if p then total k g else 0ℤ)
total-if k false g = total-zero k
total-if k true g = refl

-- Σ_u (−1)^(u·v) = 2ᵏ·[v = 0].
orthogonality : ∀ k (v : Word k) → total k (λ u → ε (dot u v)) ≡ (if null v then + (2 ^ k) else 0ℤ)
orthogonality zero v = refl
orthogonality (suc k) v = step (v F.zero) (orthogonality k (tail v))
  where
  T = total k (λ u → ε (dot u (tail v)))
  flip : total k (λ u → ε (true xor dot u (tail v))) ≡ -1ℤ * T
  flip = trans (total-cong k (λ u → ε-xor true (dot u (tail v)))) (total-scale k -1ℤ _)
  step : ∀ b → T ≡ (if null (tail v) then + (2 ^ k) else 0ℤ) →
    T + total k (λ u → ε (b xor dot u (tail v))) ≡ (if (((if b then 1 else 0) ℕ.+ weight (tail v)) ≡ᵇ 0) then + (2 ^ suc k) else 0ℤ)
  step false ih = trans (cong₂ _+_ ih ih) (double (null (tail v)))
    where
    double : ∀ c → (if c then + (2 ^ k) else 0ℤ) + (if c then + (2 ^ k) else 0ℤ) ≡ (if c then + (2 ^ suc k) else 0ℤ)
    double false = refl
    double true = trans (sym (ZP.pos-+ (2 ^ k) (2 ^ k))) (cong +_ (cong (2 ^ k ℕ.+_) (sym (Data.Nat.Properties.+-identityʳ (2 ^ k)))))
      where import Data.Nat.Properties
  step true ih = trans (cong (λ s → T + s) flip) (cancel T)
    where
    cancel : ∀ t → t + -1ℤ * t ≡ 0ℤ
    cancel = solve-∀

------------------------------------------------------------------------
-- The coset enumerator.

private
  -- Σ_{x ∈ xs} [p x]·c = c·#{x ∈ xs : p x}.
  listSum-indicator : ∀ {A : Set} (p : A → Bool) c (xs : List A) →
    listSum (λ x → if p x then c else 0ℤ) xs ≡ c * + count p xs
  listSum-indicator p c List.[] = sym (ZP.*-zeroʳ c)
  listSum-indicator p c (x List.∷ xs) with p x
  ... | true = trans (cong (λ s → c + s) (listSum-indicator p c xs)) (lift c (count p xs))
    where
    lift : ∀ c m → c + c * + m ≡ c * + (suc m)
    lift c m = (sym (trans (cong (c *_) (ZP.pos-+ 1 m)) (step c (+ m))))
      where
      step : ∀ c m → c * (+ 1 + m) ≡ c + c * m
      step = solve-∀
  ... | false = trans (ZP.+-identityˡ _) (listSum-indicator p c xs)

  if-∧ : ∀ (p q : Bool) (c : ℤ) → (if p then (if q then c else 0ℤ) else 0ℤ) ≡ (if p ∧ q then c else 0ℤ)
  if-∧ false q c = refl
  if-∧ true q c = refl

-- An integer-valued indicator sum is the natural event count.
indicator-total : ∀ {n} (p : Word n → Bool) →
  total n (λ x → if p x then 1ℤ else 0ℤ) ≡ + count p (vectors n)
indicator-total {n} p = trans (total-vectors n _) (trans (listSum-indicator p 1ℤ (vectors n)) (ZP.*-identityˡ _))

-- 2ᵏ·N(A, y, w) = Σ_u (−1)^(u·y) K_w(|Aᵀu|; n).
coset-krawtchouk : ∀ {k n} (A : Matrix k n) (y : Word k) w →
  + (2 ^ k) * + fibre A y w ≡ total k (λ u → ε (dot u y) * krawtchouk (weight (apply (tr A) u)) (zeros (apply (tr A) u)) w)
coset-krawtchouk {k} {n} A y w = sym
  (trans (total-cong k (λ u → trans (cong (ε (dot u y) *_) (sym (character-krawtchouk (apply (tr A) u) w)))
                                    (trans (sym (total-scale n (ε (dot u y)) _)) (total-cong n (λ x → inner u x)))))
  (trans (total-swap k n _)
  (trans (total-cong n (λ x → trans (total-if k (weight x ≡ᵇ w) _)
                                    (trans (cong (λ t → if weight x ≡ᵇ w then t else 0ℤ) (orthogonality k (y ⊞ apply A x)))
                                           (if-∧ (weight x ≡ᵇ w) (null (y ⊞ apply A x)) (+ (2 ^ k))))))
  (trans (total-vectors n _) (listSum-indicator _ (+ (2 ^ k)) (vectors n))))))
  where
  inner : ∀ u x → ε (dot u y) * (if weight x ≡ᵇ w then ε (dot (apply (tr A) u) x) else 0ℤ)
                ≡ (if weight x ≡ᵇ w then ε (dot u (y ⊞ apply A x)) else 0ℤ)
  inner u x = trans (sym (scale-if (ε (dot u y)) (weight x ≡ᵇ w) _))
    (cong (λ t → if weight x ≡ᵇ w then t else 0ℤ)
      (trans (sym (ε-xor (dot u y) _)) (cong ε (trans (cong (dot u y xor_) (sym (adjoint A u x))) (sym (dot-add u y (apply A x)))))))

-- The Krawtchouk sum is a nonnegative multiple of 2ᵏ.
nonnegative : ∀ {k n} (A : Matrix k n) y w →
  + 0 ≤ total k (λ u → ε (dot u y) * krawtchouk (weight (apply (tr A) u)) (zeros (apply (tr A) u)) w)
nonnegative {k} A y w = subst (+ 0 ≤_) (trans (ZP.pos-* (2 ^ k) (fibre A y w)) (coset-krawtchouk A y w)) (ℤ.+≤+ ℕ.z≤n)

------------------------------------------------------------------------
-- Normalization: Σ_y N(A, y, w) = C(n, w), from the same formula.

private
  zeros-false : ∀ {n} (v : Word n) → (∀ i → v i ≡ false) → zeros v ≡ n
  zeros-false {zero} v e = refl
  zeros-false {suc n} v e = trans (cong (λ b → (if b then 0 else 1) ℕ.+ zeros (tail v)) (e F.zero)) (cong suc (zeros-false (tail v) (λ i → e (F.suc i))))

  -- A sum supported at u = 0.
  point : ∀ k (g : Word k → ℤ) c → (∀ u → null u ≡ true → g u ≡ c) → total k (λ u → if null u then g u else 0ℤ) ≡ c
  point zero g c h = h _ refl
  point (suc k) g c h = trans (cong₂ _+_ (point k (λ u → g (cons false u)) c (λ u e → h (cons false u) e)) (total-zero k)) (ZP.+-identityʳ c)

  -- K_w(|Aᵀu|; n) at u = 0 is C(n, w).
  at-zero : ∀ {k n} (A : Matrix k n) w (u : Word k) → null u ≡ true →
    krawtchouk (weight (apply (tr A) u)) (zeros (apply (tr A) u)) w ≡ + (n C w)
  at-zero {k} {n} A w u e = trans (cong₂ (λ a b → krawtchouk a b w) (weight-false _ image) (zeros-false _ image)) (krawtchouk-binomial n w)
    where
    image : ∀ j → apply (tr A) u j ≡ false
    image j = trans (dot-comm (tr A j) u) (trans (dot-cong-zero u (null-sound u e)) refl)
      where
      dot-cong-zero : ∀ {m} (a : Word m) {b : Word m} → (∀ i → a i ≡ false) → dot a b ≡ false
      dot-cong-zero {m} a {b} z = trans (dot-comm a b) (trans (dot-cong b z) (zero-dot m b))
        where
        zero-dot : ∀ m (b : Word m) → dot b (λ _ → false) ≡ false
        zero-dot zero b = refl
        zero-dot (suc m) b = trans (cong (λ t → t xor dot (tail b) (λ _ → false)) (∧-false (b F.zero))) (zero-dot m (tail b))
          where
          ∧-false : ∀ x → (x ∧ false) ≡ false
          ∧-false false = refl
          ∧-false true = refl

normalization : ∀ {k n} (A : Matrix k n) w → total k (λ y → + fibre A y w) ≡ + (n C w)
normalization {k} {n} A w = ZP.*-cancelˡ-≡ (+ (2 ^ k)) _ _ {{nonzero}}
  (trans (sym (total-scale k (+ (2 ^ k)) _))
  (trans (total-cong k (λ y → coset-krawtchouk A y w))
  (trans (total-swap k k _)
  (trans (total-cong k (λ u → trans (total-cong k (λ y → swap-sign u y)) (trans (total-scale k (K u) _)
            (trans (cong (K u *_) (orthogonality k u)) (push (K u) (null u))))))
  (trans (point k (λ u → K u * + (2 ^ k)) (+ (n C w) * + (2 ^ k)) (λ u e → cong (_* + (2 ^ k)) (at-zero A w u e)))
         (ZP.*-comm (+ (n C w)) (+ (2 ^ k))))))))
  where
  K : Word k → ℤ
  K u = krawtchouk (weight (apply (tr A) u)) (zeros (apply (tr A) u)) w
  nonzero : ℤ.NonZero (+ (2 ^ k))
  nonzero = Data.Nat.Properties.m^n≢0 2 k
    where import Data.Nat.Properties
  swap-sign : ∀ u y → ε (dot u y) * K u ≡ K u * ε (dot y u)
  swap-sign u y = trans (ZP.*-comm (ε (dot u y)) (K u)) (cong (λ d → K u * ε d) (dot-comm u y))
  push : ∀ c p → c * (if p then + (2 ^ k) else 0ℤ) ≡ (if p then c * + (2 ^ k) else 0ℤ)
  push c false = ZP.*-zeroʳ c
  push c true = refl
