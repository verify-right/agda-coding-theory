{-# OPTIONS --safe --without-K #-}
-- Parseval's identity for the Walsh–Hadamard transform on 𝔽₂ⁿ, over ℤ.
--
-- For f : 𝔽₂ⁿ → ℤ let f̂(u) = Σ_x (−1)^(u·x) f(x) (`hat`). Then
-- (`parseval`)
--   Σ_u f̂(u)·ĝ(u) = 2ⁿ · Σ_x f(x)·g(x).
-- Proof: expand both transforms, sum over u first, and use
-- (−1)^(u·x)(−1)^(u·y) = (−1)^(u·(x ⊕ y)) and Σ_u (−1)^(u·v) = 2ⁿ·[v = 0]
-- (`CosetEnumerator.orthogonality`); the sum over y against [x ⊕ y = 0]
-- returns the value at x (`delta`). Words are functions, so g is assumed
-- to respect pointwise equality (`Ext`).
--
-- With Cauchy–Schwarz, (Σ_x |b(x)|)² ≤ 2ⁿ·Σ_x b(x)² (`cauchy-schwarz`),
-- this bounds the L1 distance of two finite measures P, Q by their
-- Walsh transforms (`l1-walsh`):
--   (Σ_x |P(x) − Q(x)|)² ≤ Σ_u (P̂(u) − Q̂(u))².
-- For probability distributions the left side is 4·TV(P, Q)², and P̂(u)
-- is the character E_P[(−1)^(u·x)]. With f the indicator of an event A,
-- Parseval expands its probability: Σ_u 1̂_A(u)·P̂(u) = 2ⁿ·P(A)
-- (`event-walsh`).
--
-- Reference: R. O'Donnell, Analysis of Boolean Functions (2014), §1.4,
-- Plancherel's theorem, stated there for the normalized transform.
module Coding.Parseval where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≡ᵇ_; _^_)
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; _+_; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Coding.Binary using (Word; dot; _⊞_; dot-add; _xor_)
open import Coding.Krawtchouk using (total; ε; ε-xor; total-cong; total-scale; total-zero)
open import Coding.CosetEnumerator using (null; orthogonality; total-swap)
open import Probability.FixedWeight using (weight; cons; tail)

-- f respects pointwise equality of words.
Ext : ∀ {n} → (Word n → ℤ) → Set
Ext {n} f = ∀ {u v : Word n} → (∀ i → u i ≡ v i) → f u ≡ f v

-- The Walsh–Hadamard transform: f̂(u) = Σ_x (−1)^(u·x) f(x).
hat : ∀ {n} → (Word n → ℤ) → Word n → ℤ
hat {n} f u = total n (λ x → ε (dot u x) * f x)

private
  null-split : ∀ b w → (((if b then 1 else 0) ℕ.+ w) ≡ᵇ 0) ≡ (not b ∧ (w ≡ᵇ 0))
  null-split false w = refl
  null-split true w = refl

  if-cong : ∀ {p q : Bool} {a : ℤ} → p ≡ q → (if p then a else 0ℤ) ≡ (if q then a else 0ℤ)
  if-cong refl = refl

  total-scaleʳ : ∀ n f c → total n (λ z → f z * c) ≡ total n f * c
  total-scaleʳ n f c = trans (total-cong n (λ z → ZP.*-comm (f z) c)) (trans (total-scale n c f) (ZP.*-comm c _))

-- Σ_y [x ⊕ y = 0]·h(y) = h(x).
delta : ∀ n (x : Word n) (h : Word n → ℤ) → Ext h → total n (λ y → if null (x ⊞ y) then h y else 0ℤ) ≡ h x
delta zero x h e = e (λ ())
delta (suc n) x h e = trans
  (cong₂ _+_ (total-cong n (λ z → if-cong (null-split (x F.zero xor false) (weight (tail x ⊞ z)))))
             (total-cong n (λ z → if-cong (null-split (x F.zero xor true) (weight (tail x ⊞ z))))))
  finish
  where
  ext : ∀ b → Ext (λ z → h (cons b z))
  ext b p = e (λ { F.zero → refl ; (F.suc i) → p i })
  finish : total n (λ z → if not (x F.zero xor false) ∧ null (tail x ⊞ z) then h (cons false z) else 0ℤ)
         + total n (λ z → if not (x F.zero xor true) ∧ null (tail x ⊞ z) then h (cons true z) else 0ℤ) ≡ h x
  finish with x F.zero in eq
  ... | false = trans (cong₂ _+_ (delta n (tail x) _ (ext false)) (total-zero n))
                  (trans (ZP.+-identityʳ _) (e (λ { F.zero → sym eq ; (F.suc i) → refl })))
  ... | true = trans (cong₂ _+_ (total-zero n) (delta n (tail x) _ (ext true)))
                 (trans (ZP.+-identityˡ _) (e (λ { F.zero → sym eq ; (F.suc i) → refl })))

-- Σ_u f̂(u)·ĝ(u) = 2ⁿ·Σ_x f(x)·g(x).
parseval : ∀ n (f g : Word n → ℤ) → Ext g →
  total n (λ u → hat f u * hat g u) ≡ + (2 ^ n) * total n (λ x → f x * g x)
parseval n f g eg =
  begin
    total n (λ u → hat f u * hat g u)
  ≡⟨ total-cong n (λ u → trans (sym (total-scaleʳ n _ (hat g u)))
       (total-cong n (λ x → sym (total-scale n (ε (dot u x) * f x) _)))) ⟩
    total n (λ u → total n (λ x → total n (λ y → (ε (dot u x) * f x) * (ε (dot u y) * g y))))
  ≡⟨ total-swap n n _ ⟩
    total n (λ x → total n (λ u → total n (λ y → (ε (dot u x) * f x) * (ε (dot u y) * g y))))
  ≡⟨ total-cong n (λ x → total-swap n n _) ⟩
    total n (λ x → total n (λ y → total n (λ u → (ε (dot u x) * f x) * (ε (dot u y) * g y))))
  ≡⟨ total-cong n (λ x → total-cong n (λ y → inner x y)) ⟩
    total n (λ x → total n (λ y → if null (x ⊞ y) then + (2 ^ n) * (f x * g y) else 0ℤ))
  ≡⟨ total-cong n (λ x → delta n x _ (λ p → cong (λ v → + (2 ^ n) * (f x * v)) (eg p))) ⟩
    total n (λ x → + (2 ^ n) * (f x * g x))
  ≡⟨ total-scale n (+ (2 ^ n)) _ ⟩
    + (2 ^ n) * total n (λ x → f x * g x)
  ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  regroup : ∀ a fx b gy → (a * fx) * (b * gy) ≡ (fx * gy) * (a * b)
  regroup = solve-∀
  if-scale : ∀ (p : Bool) c v → v * (if p then c else 0ℤ) ≡ (if p then c * v else 0ℤ)
  if-scale false c v = ZP.*-zeroʳ v
  if-scale true c v = ZP.*-comm v c
  inner : ∀ x y → total n (λ u → (ε (dot u x) * f x) * (ε (dot u y) * g y))
                ≡ (if null (x ⊞ y) then + (2 ^ n) * (f x * g y) else 0ℤ)
  inner x y = trans (total-cong n (λ u → trans (regroup (ε (dot u x)) (f x) (ε (dot u y)) (g y))
                       (cong (f x * g y *_) (trans (sym (ε-xor (dot u x) (dot u y))) (cong ε (sym (dot-add u x y)))))))
                (trans (total-scale n (f x * g y) _)
                  (trans (cong (f x * g y *_) (orthogonality n (x ⊞ y))) (if-scale (null (x ⊞ y)) (+ (2 ^ n)) (f x * g y))))

------------------------------------------------------------------------
-- Cauchy–Schwarz and the L1 bound.

open import Data.Integer.Base using (_-_; -_; _≤_; ∣_∣)
open import Coding.CosetEnumerator using (total-add)

private
  total-const : ∀ n c → total n (λ _ → c) ≡ + (2 ^ n) * c
  total-const zero c = sym (ZP.*-identityˡ c)
  total-const (suc n) c = trans (cong₂ _+_ (total-const n c) (total-const n c))
    (trans (sym (ZP.*-distribʳ-+ c (+ (2 ^ n)) (+ (2 ^ n))))
      (cong (_* c) (trans (sym (ZP.pos-+ (2 ^ n) (2 ^ n))) (cong +_ (cong (2 ^ n ℕ.+_) (sym (ℕP.+-identityʳ (2 ^ n))))))))
    where import Data.Nat.Properties as ℕP

  total-nonneg : ∀ n (f : Word n → ℤ) → (∀ x → + 0 ≤ f x) → + 0 ≤ total n f
  total-nonneg zero f h = h _
  total-nonneg (suc n) f h = ZP.+-mono-≤ (total-nonneg n _ (λ z → h _)) (total-nonneg n _ (λ z → h _))

-- (Σ_x b(x))² ≤ 2ⁿ·Σ_x b(x)².
cauchy-schwarz : ∀ n (b : Word n → ℤ) → total n b * total n b ≤ + (2 ^ n) * total n (λ x → b x * b x)
cauchy-schwarz n b = ZP.0≤i-j⇒j≤i (ZP.*-cancelˡ-≤-pos (+ 0) _ (+ 2)
  (subst (+ 0 ≤_) pairs (total-nonneg n _ (λ x → total-nonneg n _ (λ y → square (b x - b y))))))
  where
  open import Relation.Binary.PropositionalEquality using (subst)
  N = + (2 ^ n)
  T = total n b
  Q = total n (λ x → b x * b x)
  m2 = ℤ.-[1+ 1 ]
  square : ∀ a → + 0 ≤ a * a
  square (+ k) = subst (+ 0 ≤_) (ZP.pos-* k k) (ℤ.+≤+ ℕ.z≤n)
  square ℤ.-[1+ k ] = ℤ.+≤+ ℕ.z≤n
  expand : ∀ a c → (a - c) * (a - c) ≡ a * a + (c * c + (m2 * a) * c)
  expand = solve-∀
  inner : ∀ a → total n (λ y → (a - b y) * (a - b y)) ≡ N * (a * a) + (Q + (m2 * a) * T)
  inner a = trans (total-cong n (λ y → expand a (b y)))
    (trans (total-add n _ _) (cong₂ _+_ (total-const n (a * a))
      (trans (total-add n _ _) (cong (λ v → Q + v) (total-scale n (m2 * a) b)))))
  close : ∀ N Q T → N * Q + (N * Q + (m2 * T) * T) ≡ + 2 * (N * Q - T * T)
  close = solve-∀
  pairs : total n (λ x → total n (λ y → (b x - b y) * (b x - b y))) ≡ + 2 * (N * Q - T * T)
  pairs = trans (total-cong n (λ x → inner (b x))) (trans step (close N Q T))
    where
    step : total n (λ x → N * (b x * b x) + (Q + (m2 * b x) * T)) ≡ N * Q + (N * Q + (m2 * T) * T)
    step = trans (total-add n _ _) (cong₂ _+_ (total-scale n N _)
      (trans (total-add n _ _) (cong₂ _+_ (total-const n Q)
        (trans (total-scaleʳ n (λ x → m2 * b x) T) (cong (_* T) (total-scale n m2 b))))))

-- Walsh transforms bound the L1 distance: (Σ_x |d(x)|)² ≤ Σ_u d̂(u)².
-- With d = P − Q, d̂ = P̂ − Q̂ (`hat-sub`).
l1-walsh : ∀ n (d : Word n → ℤ) → Ext d →
  total n (λ x → + ∣ d x ∣) * total n (λ x → + ∣ d x ∣) ≤ total n (λ u → hat d u * hat d u)
l1-walsh n d ed = ZP.≤-trans (cauchy-schwarz n (λ x → + ∣ d x ∣))
  (ZP.≤-reflexive (trans (cong (+ (2 ^ n) *_) (total-cong n (λ x → abs-square (d x)))) (sym (parseval n d d ed))))
  where
  abs-square : ∀ a → + ∣ a ∣ * + ∣ a ∣ ≡ a * a
  abs-square (+ k) = refl
  abs-square ℤ.-[1+ k ] = refl

hat-sub : ∀ n (f g : Word n → ℤ) u → hat (λ x → f x - g x) u ≡ hat f u - hat g u
hat-sub n f g u = trans (total-cong n (λ x → split (ε (dot u x)) (f x) (g x)))
  (trans (total-add n _ _) (trans (cong (λ v → hat f u + v) (total-scale n ℤ.-[1+ 0 ] _)) (finish (hat f u) (hat g u))))
  where
  split : ∀ e a c → e * (a - c) ≡ e * a + ℤ.-[1+ 0 ] * (e * c)
  split = solve-∀
  finish : ∀ a c → a + ℤ.-[1+ 0 ] * c ≡ a - c
  finish = solve-∀

-- Probability of an event A by its Walsh expansion:
-- Σ_u 1̂_A(u)·P̂(u) = 2ⁿ·P(A), with P(A) = Σ_{x ∈ A} P(x).
indicator : ∀ {n} → (Word n → Bool) → Word n → ℤ
indicator A x = if A x then + 1 else 0ℤ

event-walsh : ∀ n (A : Word n → Bool) (P : Word n → ℤ) → Ext P →
  total n (λ u → hat (indicator A) u * hat P u) ≡ + (2 ^ n) * total n (λ x → if A x then P x else 0ℤ)
event-walsh n A P eP = trans (parseval n (indicator A) P eP) (cong (+ (2 ^ n) *_) (total-cong n (λ x → mask (A x) (P x))))
  where
  mask : ∀ b p → (if b then + 1 else 0ℤ) * p ≡ (if b then p else 0ℤ)
  mask false p = refl
  mask true p = ZP.*-identityˡ p
