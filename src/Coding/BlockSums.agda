{-# OPTIONS --safe --without-K #-}
-- Factor sums over concatenated binary words.
module Coding.BlockSums where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Fin.Base as F using (_↑ˡ_; _↑ʳ_)
open import Data.Integer.Base using (ℤ; _*_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Coding.Binary using (Word; cat)
open import Coding.Systematic using (Respects; total-cat)
open import Coding.Krawtchouk using (total; total-cong; total-scale)

left : ∀ {m k} → Word (m + k) → Word m
left {k = k} x i = x (i ↑ˡ k)
right : ∀ {m k} → Word (m + k) → Word k
right {m = m} x i = x (m ↑ʳ i)

left-cat : ∀ {m k} (a : Word m) (b : Word k) i → left (cat a b) i ≡ a i
left-cat {suc m} a b F.zero = refl
left-cat {suc m} a b (F.suc i) = left-cat (λ j → a (F.suc j)) b i
right-cat : ∀ {m k} (a : Word m) (b : Word k) i → right (cat a b) i ≡ b i
right-cat {zero} a b i = refl
right-cat {suc m} a b i = right-cat (λ j → a (F.suc j)) b i

factor : ∀ m k (f : Word m → ℤ) (g : Word k → ℤ) → Respects f → Respects g →
  total (m + k) (λ x → f (left x) * g (right x)) ≡ total m f * total k g
factor m k f g ef eg = trans (total-cat m k _ (λ e → cong₂ _*_ (ef (λ i → e _)) (eg (λ i → e _))))
  (trans (total-cong m (λ a → trans (total-cong k (λ b → cong₂ _*_ (ef (left-cat a b)) (eg (right-cat a b))))
    (total-scale k (f a) g)))
  (trans (total-cong m (λ a → ZP.*-comm (f a) (total k g)))
    (trans (total-scale m (total k g) f) (ZP.*-comm (total k g) (total m f)))))

parts-cat : ∀ {m k} (x : Word (m + k)) i → cat (left {m} {k} x) (right {m} {k} x) i ≡ x i
parts-cat {zero} x i = refl
parts-cat {suc m} x F.zero = refl
parts-cat {suc m} x (F.suc i) = parts-cat {m} (λ j → x (F.suc j)) i

open import Coding.Binary using (dot; dot-cong; dot-comm; dot-cat; _xor_)

split-dot : ∀ {m k} (x y : Word (m + k)) →
  dot x y ≡ dot (left {m} {k} x) (left {m} {k} y) xor dot (right {m} {k} x) (right {m} {k} y)
split-dot {m} {k} x y = trans (sym (dot-cong x (parts-cat {m} {k} y)))
  (trans (dot-comm x _) (trans (sym (dot-cong _ (parts-cat {m} {k} x)))
    (trans (dot-comm (cat (left {m} {k} y) (right {m} {k} y)) (cat (left {m} {k} x) (right {m} {k} x))) (dot-cat (left {m} {k} x) (left {m} {k} y) (right {m} {k} x) (right {m} {k} y)))))
