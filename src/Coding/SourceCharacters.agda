{-# OPTIONS --safe --without-K #-}
-- Joint characters and exact laws of sums of independent linear images of
-- fixed-weight sources.
--
-- A source list S = ((n₁, A₁, k₁), …, (n_r, A_r, k_r)) describes
--   Y = c ⊕ A₁X₁ ⊕ … ⊕ A_rX_r  in 𝔽₂ᵐ,
-- with X_a uniform on the weight-k_a words of 𝔽₂^(n_a), independent, and
-- A_a : 𝔽₂^(n_a) → 𝔽₂ᵐ linear. Selecting or truncating output coordinates
-- is a further linear map, so it is absorbed into the A_a.
--
-- Character law (`product-law`): for every mask M ∈ 𝔽₂ᵐ,
--   Σ_{x₁,…,x_r} (−1)^(M·Y) = (−1)^(M·c) · Π_a K_{k_a}(|A_aᵀM|; n_a),
-- where K is the Krawtchouk coefficient of `Coding.Krawtchouk`. Dividing
-- by Π_a C(n_a, k_a) gives E[(−1)^(M·Y)] = (−1)^(M·c)·Π_a B_a(|A_aᵀM|)
-- with the normalized character B_a(j) = K_{k_a}(j; n_a)/C(n_a, k_a).
-- This generalizes `Coding.LinearCharacter.linear₂` and `linear₃`.
--
-- Walsh inversion (`inversion`, `walsh`): with
-- N(S, c, y) = #{(x₁,…,x_r) : |x_a| = k_a, Y = y} (`fibre`),
--   2ᵐ · N(S, c, y) = Σ_{u ∈ 𝔽₂ᵐ} (−1)^(u·(c ⊕ y)) · Π_a K_{k_a}(|A_aᵀu|; n_a).
-- For one source and c = 0 this is `Coding.CosetEnumerator.coset-krawtchouk`.
-- Joint inclusion probabilities of output coordinates are sums of N over
-- the words y that contain them, so they follow by summing this formula.
--
-- No independence of output bits is assumed: the only independence is
-- between the sources, and it enters through the iterated sum.
-- Reference: MacWilliams and Sloane, The Theory of Error-Correcting Codes
-- (1977), Ch. 5, §2 (Fourier transform on 𝔽₂ᵐ) and §7 (Krawtchouk
-- polynomials).
module Coding.SourceCharacters where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base as ℕ using (ℕ; _≡ᵇ_; _^_)
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; 1ℤ; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; cong₂)
open import Coding.Binary using (Word; Matrix; dot; apply; tr; _⊞_; dot-add)
open import Coding.Krawtchouk using (total; total-cong; total-scale; ε; ε-xor; scale-if; krawtchouk)
open import Coding.CosetEnumerator using (null; total-swap; total-if; orthogonality)
open import Probability.FixedWeight using (weight; zeros)
import Coding.LinearCharacter as LC

-- Independent sources (n, A, k) mapping into 𝔽₂ᵐ.
data Sources (m : ℕ) : Set where
  []     : Sources m
  source : (n : ℕ) → Matrix m n → ℕ → Sources m → Sources m

-- Σ over all source tuples of weights k_a, of f(c ⊕ Σ A_a x_a).
sum : ∀ {m} → Sources m → (Word m → ℤ) → Word m → ℤ
sum [] f c = f c
sum (source n A k S) f c = total n (λ x → if weight x ≡ᵇ k then sum S f (c ⊞ apply A x) else 0ℤ)

-- Π_a K_{k_a}(|A_aᵀM|; n_a).
kernel : ∀ {m n} → Word m → Matrix m n → ℕ → ℤ
kernel M A k = krawtchouk (weight (apply (tr A) M)) (zeros (apply (tr A) M)) k

product : ∀ {m} → Sources m → Word m → ℤ
product [] M = 1ℤ
product (source n A k S) M = kernel M A k * product S M

-- Signed count Σ (−1)^(M·Y), and the joint fibre N(S, c, y).
signed : ∀ {m} → Sources m → Word m → Word m → ℤ
signed S c M = sum S (λ z → ε (dot M z)) c

fibre : ∀ {m} → Sources m → Word m → Word m → ℤ
fibre S c y = sum S (λ z → if null (z ⊞ y) then 1ℤ else 0ℤ) c

-- The character law.
product-law : ∀ {m} (S : Sources m) c M → signed S c M ≡ ε (dot M c) * product S M
product-law [] c M = sym (ZP.*-identityʳ _)
product-law (source n A k S) c M =
  trans (total-cong n pt)
    (trans (total-scale n P _)
      (trans (cong (P *_) (LC.linear A c M k)) (rearrange P (ε (dot M c)) (kernel M A k))))
  where
  P = product S M
  pt : ∀ x → (if weight x ≡ᵇ k then signed S (c ⊞ apply A x) M else 0ℤ)
           ≡ P * (if weight x ≡ᵇ k then ε (dot M (c ⊞ apply A x)) else 0ℤ)
  pt x = trans (cong (λ t → if weight x ≡ᵇ k then t else 0ℤ)
                 (trans (product-law S (c ⊞ apply A x) M) (ZP.*-comm _ P)))
           (scale-if P (weight x ≡ᵇ k) _)
  rearrange : ∀ p e q → p * (e * q) ≡ e * (q * p)
  rearrange = solve-∀

-- Walsh inversion of the joint fibre.
inversion : ∀ {m} (S : Sources m) c y →
  + (2 ^ m) * fibre S c y ≡ total m (λ u → ε (dot u y) * signed S c u)
inversion {m} [] c y = sym
  (trans (total-cong m (λ u → trans (sym (ε-xor (dot u y) (dot u c))) (cong ε (sym (dot-add u y c)))))
    (trans (orthogonality m (y ⊞ c)) (indicator (null (y ⊞ c)) (null (c ⊞ y)) (null-comm y c))))
  where
  null-comm : ∀ (a b : Word m) → null (a ⊞ b) ≡ null (b ⊞ a)
  null-comm a b = cong (_≡ᵇ 0) (Probability.FixedWeight.weight-cong {u = a ⊞ b} {v = b ⊞ a} (λ i → Data.Bool.Properties.xor-comm (a i) (b i)))
    where import Probability.FixedWeight; import Data.Bool.Properties
  indicator : ∀ p q → p ≡ q → (if p then + (2 ^ m) else 0ℤ) ≡ + (2 ^ m) * (if q then 1ℤ else 0ℤ)
  indicator false .false refl = sym (ZP.*-zeroʳ (+ (2 ^ m)))
  indicator true .true refl = sym (ZP.*-identityʳ (+ (2 ^ m)))
inversion {m} (source n A k S) c y = sym
  (trans (total-cong m (λ u → trans (sym (total-scale n (ε (dot u y)) _))
                                   (total-cong n (λ x → sym (scale-if (ε (dot u y)) (weight x ≡ᵇ k) _)))))
  (trans (total-swap m n _)
  (trans (total-cong n (λ x → trans (total-if m (weight x ≡ᵇ k) _)
                                   (trans (cong (λ t → if weight x ≡ᵇ k then t else 0ℤ) (sym (inversion S (c ⊞ apply A x) y)))
                                          (scale-if (+ (2 ^ m)) (weight x ≡ᵇ k) _))))
         (total-scale n (+ (2 ^ m)) _))))

-- Inversion in closed form: only Krawtchouk values appear.
walsh : ∀ {m} (S : Sources m) c y →
  + (2 ^ m) * fibre S c y ≡ total m (λ u → ε (dot u (c ⊞ y)) * product S u)
walsh {m} S c y = trans (inversion S c y) (total-cong m (λ u →
  trans (cong (ε (dot u y) *_) (product-law S c u))
    (trans (sym (ZP.*-assoc (ε (dot u y)) (ε (dot u c)) (product S u)))
      (cong (_* product S u) (trans (sym (ε-xor (dot u y) (dot u c)))
        (cong ε (trans (Data.Bool.Properties.xor-comm (dot u y) (dot u c)) (sym (dot-add u c y)))))))))
  where import Data.Bool.Properties

------------------------------------------------------------------------
-- Expectations in the Walsh basis. For any test function f on 𝔽₂ᵐ,
--   2ᵐ · Σ_y f(y)·N(S, c, y) = Σ_u f̂_c(u) · Π_a K_{k_a}(|A_aᵀu|; n_a),
--   f̂_c(u) = Σ_y f(y)·(−1)^(u·(c ⊕ y))                    (`expectation`).
-- Dividing by 2ᵐ·Π_a C(n_a, k_a), the expectation of any function of the noise is a finite
-- combination of joint characters, with no independence of output
-- coordinates. For a product f = Π_i f_i over disjoint coordinate blocks,
-- f̂ factorizes into the block transforms, so only masks u supported on
-- the blocks where f_i is non-constant contribute.
expectation : ∀ {m} (S : Sources m) c (f : Word m → ℤ) →
  + (2 ^ m) * total m (λ y → f y * fibre S c y)
    ≡ total m (λ u → total m (λ y → f y * ε (dot u (c ⊞ y))) * product S u)
expectation {m} S c f =
  trans (sym (total-scale m (+ (2 ^ m)) _))
  (trans (total-cong m (λ y → trans (re (+ (2 ^ m)) (f y) (fibre S c y))
                               (trans (cong (f y *_) (walsh S c y)) (sym (total-scale m (f y) _)))))
  (trans (total-swap m m _)
         (total-cong m (λ u → trans (total-cong m (λ y → re₂ (f y) (ε (dot u (c ⊞ y))) (product S u)))
                                  (trans (total-scale m (product S u) _) (ZP.*-comm (product S u) _))))))
  where
  re : ∀ a b c → a * (b * c) ≡ b * (a * c)
  re = solve-∀
  re₂ : ∀ a b c → a * (b * c) ≡ c * (a * b)
  re₂ = solve-∀

-- Example: m = 4, sources (shift, weight 1) and (identity, weight 1),
-- c = 0, y = 1100. The pairs (x₁, x₂) with shift·x₁ ⊕ x₂ = 1100 are
-- x₁ = e₁, x₂ = e₀ and x₁ = e₂, x₂ = e₁ (x ↦ shift·x moves e_{i+1} to e_i),
-- so N = 2, and the Krawtchouk side gives 16·2 = 32.

private
  module Example where
    open import Data.Fin.Base using (Fin; zero; suc)
    open import Data.Fin.Properties using (_≟_)
    open import Relation.Nullary.Decidable using (does)

    next : Fin 4 → Fin 4
    next zero = suc zero
    next (suc zero) = suc (suc zero)
    next (suc (suc zero)) = suc (suc (suc zero))
    next (suc (suc (suc zero))) = zero

    shift identity : Matrix 4 4
    shift i j = does (j ≟ next i)
    identity i j = does (j ≟ i)

    S : Sources 4
    S = source 4 shift 1 (source 4 identity 1 [])

    y : Word 4
    y zero = true
    y (suc zero) = true
    y _ = false

    direct : fibre S (λ _ → false) y ≡ + 2
    direct = refl

    fourier : total 4 (λ u → ε (dot u ((λ _ → false) ⊞ y)) * product S u) ≡ + 32
    fourier = refl

------------------------------------------------------------------------
-- Moments of the weight.
--
-- With s(y) = Σ_i (−1)^(y_i) = m − 2|y|, the power s(y)^r expands over
-- r-tuples of coordinates (`moment`):
--   Σ_{x₁,…} (−1)^(M·Y) s(Y)^r = Φ_r(M),
--   Φ₀(M) = Σ_{x₁,…} (−1)^(M·Y),   Φ_{r+1}(M) = Σ_i Φ_r(M ⊕ δᵢ),
-- so every raw moment of the weight of Y is a finite combination of
-- joint characters, each a product of Krawtchouk values (`product-law`).
-- With M = 0: Σ (m − 2|Y|)^r = Σ_{i₁,…,i_r} Π_a K_{k_a}(|A_aᵀ(δ_{i₁} ⊕ … ⊕ δ_{i_r})|; n_a).

open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_)
import Data.List.Base
open import Coding.Krawtchouk using (listSum)
open import Coding.Binary using (delta)

-- Σ_{i < m} f(i), as a list sum.
coordinates : ∀ m → List (Fin m)
coordinates m = Data.List.Base.allFin m

spin : ∀ {m} → Word m → ℤ
spin {m} y = listSum (λ i → ε (y i)) (coordinates m)

_^ℤ_ : ℤ → ℕ → ℤ
a ^ℤ ℕ.zero = 1ℤ
a ^ℤ ℕ.suc r = a * (a ^ℤ r)

Φ : ∀ {m} → Sources m → Word m → ℕ → Word m → ℤ
Φ S c ℕ.zero M = signed S c M
Φ {m} S c (ℕ.suc r) M = listSum (λ i → Φ S c r (M ⊞ delta i)) (coordinates m)

private
  open import Coding.CosetEnumerator using (total-add)
  open import Coding.Krawtchouk using (total-zero)
  open import Coding.Binary using (dot-add-left; dot-unit; dot-comm)

  listSum-cong : ∀ {I : Set} {f g : I → ℤ} → (∀ i → f i ≡ g i) → ∀ is → listSum f is ≡ listSum g is
  listSum-cong e [] = refl
  listSum-cong e (i ∷ is) = cong₂ ℤ._+_ (e i) (listSum-cong e is)

  listSum-scale : ∀ {I : Set} (a : ℤ) (f : I → ℤ) is → listSum (λ i → a * f i) is ≡ a * listSum f is
  listSum-scale a f [] = sym (ZP.*-zeroʳ a)
  listSum-scale a f (i ∷ is) = trans (cong (λ t → a * f i ℤ.+ t) (listSum-scale a f is)) (sym (ZP.*-distribˡ-+ a (f i) _))

  listSum-scaleʳ : ∀ {I : Set} (a : ℤ) (f : I → ℤ) is → listSum (λ i → f i * a) is ≡ listSum f is * a
  listSum-scaleʳ a f is = trans (listSum-cong (λ i → ZP.*-comm (f i) a) is) (trans (listSum-scale a f is) (ZP.*-comm a _))

  if-+ : ∀ (b : Bool) (u v : ℤ) → (if b then u ℤ.+ v else 0ℤ) ≡ (if b then u else 0ℤ) ℤ.+ (if b then v else 0ℤ)
  if-+ false u v = refl
  if-+ true u v = refl

  sum-cong : ∀ {m} (S : Sources m) {f g : Word m → ℤ} → (∀ z → f z ≡ g z) → ∀ c → sum S f c ≡ sum S g c
  sum-cong [] e c = e c
  sum-cong (source n A k S) e c = total-cong n (λ x → cong (λ t → if weight x ≡ᵇ k then t else 0ℤ) (sum-cong S e _))

  sum-zero : ∀ {m} (S : Sources m) c → sum S (λ _ → 0ℤ) c ≡ 0ℤ
  sum-zero [] c = refl
  sum-zero (source n A k S) c = trans (total-cong n (λ x → cong (λ t → if weight x ≡ᵇ k then t else 0ℤ) (sum-zero S _) |> λ e → trans e (z (weight x ≡ᵇ k)))) (total-zero n)
    where
    _|>_ : ∀ {A B : Set} → A → (A → B) → B
    a |> f = f a
    z : ∀ b → (if b then 0ℤ else 0ℤ) ≡ 0ℤ
    z false = refl
    z true = refl

  sum-add : ∀ {m} (S : Sources m) (f g : Word m → ℤ) c → sum S (λ z → f z ℤ.+ g z) c ≡ sum S f c ℤ.+ sum S g c
  sum-add [] f g c = refl
  sum-add (source n A k S) f g c =
    trans (total-cong n (λ x → trans (cong (λ t → if weight x ≡ᵇ k then t else 0ℤ) (sum-add S f g _)) (if-+ (weight x ≡ᵇ k) _ _)))
          (total-add n _ _)

  sum-list : ∀ {m} {I : Set} (S : Sources m) (f : I → Word m → ℤ) is c →
    sum S (λ z → listSum (λ i → f i z) is) c ≡ listSum (λ i → sum S (f i) c) is
  sum-list S f [] c = sum-zero S c
  sum-list S f (i ∷ is) c = trans (sum-add S (f i) _ c) (cong (λ t → sum S (f i) c ℤ.+ t) (sum-list S f is c))

  -- (−1)^(M·y)·s(y) = Σ_i (−1)^((M ⊕ δᵢ)·y).
  spin-step : ∀ {m} (M y : Word m) → ε (dot M y) * spin y ≡ listSum (λ i → ε (dot (M ⊞ delta i) y)) (coordinates m)
  spin-step {m} M y = trans (sym (listSum-scale (ε (dot M y)) _ (coordinates m)))
    (listSum-cong (λ i → sym (trans (cong ε (trans (dot-add-left M (delta i) y) (cong (dot M y Coding.Binary.xor_) (trans (dot-comm (delta i) y) (dot-unit y i)))))
                                    (ε-xor (dot M y) (y i)))) (coordinates m))
    where import Coding.Binary

moment : ∀ {m} (S : Sources m) c r M → sum S (λ y → ε (dot M y) * (spin y ^ℤ r)) c ≡ Φ S c r M
moment S c ℕ.zero M = sum-cong S (λ y → ZP.*-identityʳ _) c
moment {m} S c (ℕ.suc r) M =
  trans (sum-cong S pt c) (trans (sum-list S _ (coordinates m) c) (listSum-cong (λ i → moment S c r (M ⊞ delta i)) (coordinates m)))
  where
  pt : ∀ y → ε (dot M y) * (spin y * (spin y ^ℤ r)) ≡ listSum (λ i → ε (dot (M ⊞ delta i) y) * (spin y ^ℤ r)) (coordinates m)
  pt y = trans (sym (ZP.*-assoc (ε (dot M y)) (spin y) _))
    (trans (cong (_* (spin y ^ℤ r)) (spin-step M y)) (sym (listSum-scaleʳ (spin y ^ℤ r) _ (coordinates m))))

-- In the example above (shift and identity, weight 1 each), Y = 0 for the
-- 4 pairs with shift·x₁ = x₂ and |Y| = 2 otherwise, so
-- Σ (4 − 2|Y|)² = 4·16 = 64, and Φ₂(0) gives the same value.
private
  second : Φ Example.S (λ _ → false) 2 (λ _ → false) ≡ + 64
  second = refl
  second-direct : sum Example.S (λ y → spin y ^ℤ 2) (λ _ → false) ≡ + 64
  second-direct = refl
