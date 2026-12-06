{-# OPTIONS --safe --without-K #-}
-- Nonempty fibres of a binary linear map all have the same size.
--
-- For H : 𝔽₂ⁿ → 𝔽₂ᵐ, t ∈ 𝔽₂ⁿ and any f on 𝔽₂ᵐ that respects
-- pointwise equality (`shift`):
--   Σ_x f(Hx ⊕ Ht) = Σ_x f(Hx),
-- because x ↦ x ⊕ t is a bijection and H(x ⊕ t) = Hx ⊕ Ht. Taking
-- f = [· = 0] gives #{x : Hx = Ht} = #{x : Hx = 0} = 2^(n − rank H):
-- every pattern y = Ht in the image occurs equally often. For affine
-- Reed–Muller words cᵢ(x) = aᵢ·x + bᵢ, the membership pattern of a
-- coordinate x is Ax + b, so each pattern in b + im A occurs
-- 2^(m − rank A) times (per repetition) and every other pattern never.
module Coding.AffineFibres where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ)
open import Relation.Binary.PropositionalEquality using (_≡_; trans)
open import Coding.Binary using (Word; Matrix; apply; apply-cong; syndrome-add; _⊞_)
open import Coding.Krawtchouk using (total; total-cong)
open import Coding.Systematic using (Respects; translate)

shift : ∀ {m} n (H : Matrix m n) (f : Word m → ℤ) → Respects f → ∀ t →
  total n (λ x → f (apply H x ⊞ apply H t)) ≡ total n (λ x → f (apply H x))
shift n H f r t =
  trans (total-cong n (λ x → r (λ i → Relation.Binary.PropositionalEquality.sym (syndrome-add H x t i))))
    (translate n (λ x → f (apply H x)) (λ {a} {b} e → r (apply-cong H a b e)) t)
  where import Relation.Binary.PropositionalEquality
