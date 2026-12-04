{-# OPTIONS --safe --without-K #-}
-- The second-moment (Chung–Erdős) lower bound on the number of patterns
-- with a strictly closer competitor.
--
-- For a pattern e let k_e = #{c : c strictly closer}. Then
--   * k_e² = k_e + 2·#{c < c′ : c, c′ closer}   (`square`);
--   * k_e = 0 unless the pattern is lost          (`silent`).
-- Summing, with S = Σ_e k_e = Σ_c #{e : c closer} and P = Σ_e #{closer pairs}:
--
--   S² ≤ F·(S + 2P)                                (`chung-erdos`),
--
-- the inequality P(∪ A_c) ≥ (Σ P(A_c))² / Σ_{c,c′} P(A_c ∩ A_c′) of
-- K. L. Chung and P. Erdős, *On the application of the Borel–Cantelli
-- lemma*, Trans. Amer. Math. Soc. 72 (1952) 179–186,
-- doi:10.1090/S0002-9947-1952-0045327-5, for the events A_c = "c is
-- strictly closer". It is the Cauchy–Schwarz inequality (Σ k_e·[lost])² ≤
-- F·Σ k_e². The proof here avoids division: for each pattern,
-- 2·F·S·k_e ≤ F²·k_e² + S²·[lost] (2uv ≤ u² + v²); summing gives
-- 2F·S² ≤ F²(S + 2P) + F·S², then cancel F.
-- Summing instead (k_e − r)(k_e − r − 1) ≥ 0 over lost patterns gives, for
-- every integer r ≥ 0,
--
--   2r·S ≤ r(r + 1)·F + 2P                         (`dawson-sankoff`),
--
-- the bound of D. A. Dawson and D. Sankoff, *An inequality for
-- probabilities*, Proc. Amer. Math. Soc. 18 (1967) 504–507; the best r is
-- 1 + ⌊2P/S⌋. Both are generic in `Support` (`cauchy-schwarz`,
-- `dawson-sankoff`) for any weights a, b with b ∈ {0, 1} and a·b = a.
-- Compared with the Bonferroni bound S − P ≤ F of
-- `Coding.TieOutcomes.losses-lower`: S²/(S + 2P) ≥ S − P iff 2P ≥ S (or
-- P = 0), and it stays positive when P > S, where Bonferroni is negative.
module Coding.ChungErdos where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Coding.TieBound using (Outcome; lost; tied)
open import Coding.TieOutcomes using (Comparison; closer; equal; farther; outcome; lostℕ; sumFin; is-closer;
  closer-pairs; total; total-mono; exchange; F; closers; pairs)

-- Number of strictly closer competitors of one pattern.
k : ∀ {m} → (Fin m → Comparison) → ℕ
k c = sumFin (λ i → is-closer (c i))

------------------------------------------------------------------------
-- One pattern.

square : ∀ {m} (c : Fin m → Comparison) → k c * k c ≡ k c + 2 * closer-pairs c
square {zero} c = refl
square {suc m} c with c zero
... | closer = step (k (λ i → c (suc i))) (closer-pairs (λ i → c (suc i))) (square (λ i → c (suc i)))
  where
  expand : ∀ r → suc r * suc r ≡ suc (2 * r + r * r)
  expand = solve-∀
  collect : ∀ r p → suc (2 * r + (r + 2 * p)) ≡ suc r + 2 * (1 * r + p)
  collect = solve-∀
  step : ∀ r p → r * r ≡ r + 2 * p → suc r * suc r ≡ suc r + 2 * (1 * r + p)
  step r p e = trans (expand r) (trans (cong (λ q → suc (2 * r + q)) e) (collect r p))
... | equal = square (λ i → c (suc i))
... | farther = square (λ i → c (suc i))

silent : ∀ {m} (c : Fin m → Comparison) → k c * lostℕ (outcome c) ≡ k c
silent {zero} c = refl
silent {suc m} c with c zero
... | closer = NP.*-identityʳ _
... | farther = silent (λ i → c (suc i))
... | equal with outcome (λ i → c (suc i)) | silent (λ i → c (suc i))
...   | lost | e = e
...   | tied t | e = e

lost≤1 : ∀ o → lostℕ o ≤ 1
lost≤1 lost = s≤s z≤n
lost≤1 (tied t) = z≤n

------------------------------------------------------------------------
-- Arithmetic.

-- 2uv ≤ u² + v².
am-gm : ∀ u v → 2 * u * v ≤ u * u + v * v
am-gm u v with NP.≤-total u v
... | inj₁ u≤v = subst (λ w → 2 * u * w ≤ u * u + w * w) (NP.m+[n∸m]≡n u≤v) (near u (v ∸ u))
  where
  near : ∀ u d → 2 * u * (u + d) ≤ u * u + (u + d) * (u + d)
  near u d = subst (2 * u * (u + d) ≤_) (sym (eq u d)) (NP.m≤m+n _ _)
    where
    eq : ∀ u d → u * u + (u + d) * (u + d) ≡ 2 * u * (u + d) + d * d
    eq = solve-∀
... | inj₂ v≤u = subst₂ _≤_ (swap₁ v u) (NP.+-comm (v * v) (u * u)) (am-gm-near v u v≤u)
  where
  swap₁ : ∀ v u → 2 * v * u ≡ 2 * u * v
  swap₁ = solve-∀
  am-gm-near : ∀ v u → v ≤ u → 2 * v * u ≤ v * v + u * u
  am-gm-near v u v≤u = subst (λ w → 2 * v * w ≤ v * v + w * w) (NP.m+[n∸m]≡n v≤u) (near v (u ∸ v))
    where
    near : ∀ u d → 2 * u * (u + d) ≤ u * u + (u + d) * (u + d)
    near u d = subst (2 * u * (u + d) ≤_) (sym (eq u d)) (NP.m≤m+n _ _)
      where
      eq : ∀ u d → u * u + (u + d) * (u + d) ≡ 2 * u * (u + d) + d * d
      eq = solve-∀

-- (k − r)(k − r − 1) ≥ 0 for integers: 2rk + k ≤ r(r + 1) + k².
integer-square : ∀ r k → 2 * r * k + k ≤ r * suc r + k * k
integer-square r k with NP.≤-total k r
... | inj₁ k≤r = subst (λ t → 2 * t * k + k ≤ t * suc t + k * k) (NP.m+[n∸m]≡n k≤r) (below k (r ∸ k))
  where
  below : ∀ k d → 2 * (k + d) * k + k ≤ (k + d) * suc (k + d) + k * k
  below k d = subst (2 * (k + d) * k + k ≤_) (sym (eq k d)) (NP.m≤m+n _ _)
    where
    eq : ∀ k d → (k + d) * suc (k + d) + k * k ≡ (2 * (k + d) * k + k) + (d * d + d)
    eq = solve-∀
... | inj₂ r≤k = subst (λ t → 2 * r * t + t ≤ r * suc r + t * t) (NP.m+[n∸m]≡n r≤k) (above r (k ∸ r))
  where
  above : ∀ r d → 2 * r * (r + d) + (r + d) ≤ r * suc r + (r + d) * (r + d)
  above r zero = NP.≤-reflexive (eq r)
    where
    eq : ∀ r → 2 * r * (r + 0) + (r + 0) ≡ r * suc r + (r + 0) * (r + 0)
    eq = solve-∀
  above r (suc d) = subst (2 * r * (r + suc d) + (r + suc d) ≤_) (sym (eq r d)) (NP.m≤m+n _ _)
    where
    eq : ∀ r d → r * suc r + (r + suc d) * (r + suc d) ≡ (2 * r * (r + suc d) + (r + suc d)) + (d * suc d)
    eq = solve-∀

total-scale : ∀ {A : Set} (a : ℕ) (f : A → ℕ) xs → total (λ x → a * f x) xs ≡ a * total f xs
total-scale a f [] = sym (NP.*-zeroʳ a)
total-scale a f (x ∷ xs) = trans (cong (a * f x +_) (total-scale a f xs)) (sym (NP.*-distribˡ-+ a (f x) (total f xs)))

total-+ : ∀ {A : Set} (f g : A → ℕ) xs → total (λ x → f x + g x) xs ≡ total f xs + total g xs
total-+ f g [] = refl
total-+ f g (x ∷ xs) = trans (cong (f x + g x +_) (total-+ f g xs)) (swap (f x) (g x) _ _)
  where
  swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap = solve-∀

------------------------------------------------------------------------
-- Cauchy–Schwarz for weights supported on {b = 1}, in ℕ.

module Support {A : Set} (a b : A → ℕ) (on : ∀ x → a x * b x ≡ a x) (b≤1 : ∀ x → b x ≤ 1) where

  vanish : ∀ x → b x ≡ 0 → a x ≡ 0
  vanish x e = trans (sym (on x)) (trans (cong (a x *_) e) (NP.*-zeroʳ (a x)))

  -- 2·F·S·a ≤ F²·a² + S²·b.
  pointwise : ∀ f s x → 2 * f * s * a x ≤ f * f * (a x * a x) + s * s * b x
  pointwise f s x with b x | b≤1 x | vanish x
  ... | zero | _ | v = subst (λ t → 2 * f * s * t ≤ f * f * (t * t) + s * s * 0) (sym (v refl)) (NP.≤-reflexive (z f s))
    where
    z : ∀ f s → 2 * f * s * 0 ≡ f * f * (0 * 0) + s * s * 0
    z = solve-∀
  ... | suc zero | _ | _ = subst₂ _≤_ (l (f) s (a x)) (r f s (a x)) (am-gm (f * a x) s)
    where
    l : ∀ f s t → 2 * (f * t) * s ≡ 2 * f * s * t
    l = solve-∀
    r : ∀ f s t → f * t * (f * t) + s * s ≡ f * f * (t * t) + s * s * 1
    r = solve-∀
  ... | suc (suc _) | s≤s () | _

  -- 2r·a + a ≤ r(r + 1)·b + a².
  pointwise-ds : ∀ r x → 2 * r * a x + a x ≤ r * suc r * b x + a x * a x
  pointwise-ds r x with b x | b≤1 x | vanish x
  ... | zero | _ | v = subst (λ t → 2 * r * t + t ≤ r * suc r * 0 + t * t) (sym (v refl)) (NP.≤-reflexive (z r))
    where
    z : ∀ r → 2 * r * 0 + 0 ≡ r * suc r * 0 + 0 * 0
    z = solve-∀
  ... | suc zero | _ | _ = subst (2 * r * a x + a x ≤_) (cong (_+ a x * a x) (sym (NP.*-identityʳ (r * suc r)))) (integer-square r (a x))
  ... | suc (suc _) | s≤s () | _

  -- Dawson–Sankoff: 2r·Σa + Σa ≤ r(r + 1)·Σb + Σa², for every r.
  dawson-sankoff : ∀ r xs → 2 * r * total a xs + total a xs ≤ r * suc r * total b xs + total (λ x → a x * a x) xs
  dawson-sankoff r xs = subst₂ _≤_
    (trans (total-+ (λ x → 2 * r * a x) a xs) (cong (_+ total a xs) (total-scale (2 * r) a xs)))
    (trans (total-+ (λ x → r * suc r * b x) (λ x → a x * a x) xs) (cong (_+ total (λ x → a x * a x) xs) (total-scale (r * suc r) b xs)))
    (total-mono (pointwise-ds r) xs)

  all-zero : ∀ xs → total b xs ≡ 0 → total a xs ≡ 0
  all-zero [] e = refl
  all-zero (x ∷ xs) e = cong₂ _+_ (vanish x (NP.m+n≡0⇒m≡0 (b x) e)) (all-zero xs (NP.m+n≡0⇒n≡0 (b x) e))

  -- (Σ a)² ≤ (Σ b)·(Σ a²).
  cauchy-schwarz : ∀ xs → total a xs * total a xs ≤ total b xs * total (λ x → a x * a x) xs
  cauchy-schwarz xs with total b xs in eF
  ... | zero = subst (λ t → t * t ≤ 0) (sym (all-zero xs eF)) z≤n
  ... | suc f = NP.*-cancelˡ-≤ (suc f) (NP.+-cancelʳ-≤ (suc f * (S * S)) _ _ (subst₂ _≤_ lhs rhs summed))
    where
    S Q : ℕ
    S = total a xs
    Q = total (λ x → a x * a x) xs
    F′ = suc f
    summed : total (λ x → 2 * F′ * S * a x) xs ≤ total (λ x → F′ * F′ * (a x * a x) + S * S * b x) xs
    summed = total-mono (pointwise F′ S) xs
    lhs : total (λ x → 2 * F′ * S * a x) xs ≡ F′ * (S * S) + F′ * (S * S)
    lhs = trans (total-scale (2 * F′ * S) a xs) (eq F′ S)
      where
      eq : ∀ f s → 2 * f * s * s ≡ f * (s * s) + f * (s * s)
      eq = solve-∀
    rhs : total (λ x → F′ * F′ * (a x * a x) + S * S * b x) xs ≡ F′ * (F′ * Q) + F′ * (S * S)
    rhs = trans (total-+ (λ x → F′ * F′ * (a x * a x)) (λ x → S * S * b x) xs)
      (trans (cong₂ _+_ (total-scale (F′ * F′) (λ x → a x * a x) xs) (trans (total-scale (S * S) b xs) (cong (S * S *_) eF)))
        (eq F′ S Q))
      where
      eq : ∀ f s q → f * f * q + s * s * f ≡ f * (f * q) + f * (s * s)
      eq = solve-∀

------------------------------------------------------------------------
-- The bound for competitor comparisons.

module _ {A : Set} {m : ℕ} (compare : A → Fin m → Comparison) (xs : List A) where

  private
    a b : A → ℕ
    a x = k (compare x)
    b x = lostℕ (outcome (compare x))

  -- S² ≤ F·(S + 2P), with S = Σ_c #{e : c closer}, P = Σ_{c<c′} #{e : c, c′ closer}.
  private
    S≡ : total a xs ≡ sumFin (closers compare xs)
    S≡ = exchange (λ x i → is-closer (compare x i)) xs
    Q≡ : total (λ x → a x * a x) xs ≡ sumFin (closers compare xs) + 2 * pairs compare xs
    Q≡ = trans (trans (total-cong xs) (total-+ a (λ x → 2 * closer-pairs (compare x)) xs))
      (cong₂ _+_ S≡ (total-scale 2 (λ x → closer-pairs (compare x)) xs))
      where
      total-cong : ∀ ys → total (λ x → a x * a x) ys ≡ total (λ x → a x + 2 * closer-pairs (compare x)) ys
      total-cong [] = refl
      total-cong (y ∷ ys) = cong₂ _+_ (square (compare y)) (total-cong ys)

  -- Dawson–Sankoff: 2r·S ≤ r(r + 1)·F + 2P for every r.
  dawson-sankoff : ∀ r → 2 * r * sumFin (closers compare xs) ≤ r * suc r * F compare xs + 2 * pairs compare xs
  dawson-sankoff r = NP.+-cancelʳ-≤ S _ _ (subst₂ _≤_ (cong (λ t → 2 * r * t + t) S≡)
      (trans (cong (r * suc r * F compare xs +_) Q≡) (re (r * suc r * F compare xs) S (2 * pairs compare xs)))
      (Support.dawson-sankoff a b (λ x → silent (compare x)) (λ x → lost≤1 (outcome (compare x))) r xs))
    where
    S = sumFin (closers compare xs)
    re : ∀ x s p → x + (s + p) ≡ (x + p) + s
    re = solve-∀

  chung-erdos : sumFin (closers compare xs) * sumFin (closers compare xs)
              ≤ F compare xs * (sumFin (closers compare xs) + 2 * pairs compare xs)
  chung-erdos = subst₂ _≤_ (cong₂ _*_ S≡ S≡) (cong (F compare xs *_) Q≡)
    (Support.cauchy-schwarz a b (λ x → silent (compare x)) (λ x → lost≤1 (outcome (compare x))) xs)

