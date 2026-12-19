{-# OPTIONS --safe --without-K #-}
-- Block failures of a received word that is uniform on a weight shell.
--
-- A received word is a tuple of blocks. Each block is a finite set of points
-- with a size (`Block`); `bits m` is the set of binary words of length m
-- sized by Hamming weight, and the lengths may differ between blocks.
-- Block i, received as a, is decoded correctly with weight sᵢ(a) and wrongly
-- with weight fᵢ(a), independently across blocks given the blocks: for
-- instance an inner decoder with independent randomness per block, or a
-- deterministic one (s, f ∈ {0, 1}). With
--   Gᵢ(w) = Σ_{size a = w} sᵢ(a),   Bᵢ(w) = Σ_{size a = w} fᵢ(a),
-- `block-shells` states
--   Σ_{tuples v, size v = W} Pr[exactly j blocks fail | v] = [z^W u^j] Πᵢ Σ_w (Gᵢ(w) + u·Bᵢ(w)) z^w,
-- the coefficient being computed one factor at a time (`shellLaw`). For
-- bit blocks, divided by C(Σ mᵢ, W), the left side is Pr[exactly j
-- failures] for a received word uniform of weight W. An outer decoder
-- correcting t block errors then succeeds with probability at least
-- Σ_{j ≤ t} of it (`block-at-most`).
--
-- Conditioning is on the whole tuple of blocks: block failures are
-- independent given the blocks, not given only the total weight.
--
-- `shellLaw-compose` writes the coefficient as Σ over size compositions
-- w₁ + … + w_k = W of Pr[exactly j failures] for independent blocks with
-- success and failure weights (Gᵢ(wᵢ), Bᵢ(wᵢ)). So `atMost-improve` applies
-- to each composition: `Bounds.shell-improve` shows that replacing (G, B)
-- by (G − d, B + d), d ≥ 0, in any factor does not increase the at-most-t
-- coefficient. In particular, if Aᵢ(w) ≥ Bᵢ(w) bounds the failure count of
-- each shell, then (C(mᵢ, w) − Aᵢ(w), Aᵢ(w)) gives a lower bound on
-- Pr[at most t failures], as long as these weights are nonnegative.
--
-- This is the corrected form of Proposition 2 and Theorem 1 of Bitzer et
-- al., ePrint 2025/2259 (see agda-hqc `HQC.CompressionCounterexamples`).
open import Algebra.Bundles using (CommutativeSemiring)
module Coding.BlockFailure {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as N using (ℕ; zero; suc; _∸_; _≤ᵇ_; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.List.Base using (List; []; _∷_; map; concatMap; _++_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
import Data.Unit.Polymorphic as U
open import Relation.Binary.PropositionalEquality as E using (_≡_)
import Relation.Binary.Reasoning.Setoid as Reasoning
open import Probability.FixedWeight using (Vector; weight; vectors)
open import Probability.FailureCount R as FC using (Outcome; exactly; atMost)
open import Probability.Order R using (Ordered)
open import Level using (_⊔_)

open Reasoning setoid

------------------------------------------------------------------------
-- Sums

[_] : Bool → Carrier
[ b ] = if b then 1# else 0#

-- Σ_{x ∈ xs} f(x).
total : ∀ {A : Set} → (A → Carrier) → List A → Carrier
total f [] = 0#
total f (x ∷ xs) = f x + total f xs

-- Σ_{w = 0}^{W} g(w).
upto : (ℕ → Carrier) → ℕ → Carrier
upto g zero = g 0
upto g (suc W) = g 0 + upto (λ w → g (suc w)) W

private
  total-cong : ∀ {A : Set} {f g : A → Carrier} → (∀ x → f x ≈ g x) → ∀ xs → total f xs ≈ total g xs
  total-cong h [] = refl
  total-cong h (x ∷ xs) = +-cong (h x) (total-cong h xs)

  total-++ : ∀ {A : Set} (f : A → Carrier) xs ys → total f (xs ++ ys) ≈ total f xs + total f ys
  total-++ f [] ys = sym (+-identityˡ _)
  total-++ f (x ∷ xs) ys = trans (+-congˡ (total-++ f xs ys)) (sym (+-assoc _ _ _))

  total-map : ∀ {A B : Set} (f : B → Carrier) (g : A → B) xs → total f (map g xs) ≈ total (λ x → f (g x)) xs
  total-map f g [] = refl
  total-map f g (x ∷ xs) = +-congˡ (total-map f g xs)

  total-concatMap : ∀ {A B : Set} (f : B → Carrier) (g : A → List B) xs →
    total f (concatMap g xs) ≈ total (λ x → total f (g x)) xs
  total-concatMap f g [] = refl
  total-concatMap f g (x ∷ xs) = trans (total-++ f (g x) (concatMap g xs)) (+-congˡ (total-concatMap f g xs))

  total-* : ∀ {A : Set} k (f : A → Carrier) xs → total (λ x → k * f x) xs ≈ k * total f xs
  total-* k f [] = sym (zeroʳ k)
  total-* k f (x ∷ xs) = trans (+-congˡ (total-* k f xs)) (sym (distribˡ k _ _))

  total-+ : ∀ {A : Set} (f g : A → Carrier) xs → total (λ x → f x + g x) xs ≈ total f xs + total g xs
  total-+ f g [] = sym (+-identityˡ 0#)
  total-+ f g (x ∷ xs) = trans (+-congˡ (total-+ f g xs)) (swap (f x) (g x) (total f xs) (total g xs))
    where
    swap : ∀ a b c d → (a + b) + (c + d) ≈ (a + c) + (b + d)
    swap a b c d = trans (+-assoc a b (c + d)) (trans (+-congˡ (trans (sym (+-assoc b c d))
      (trans (+-congʳ (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))

  upto-cong : ∀ {f g} → (∀ w → f w ≈ g w) → ∀ W → upto f W ≈ upto g W
  upto-cong h zero = h 0
  upto-cong h (suc W) = +-cong (h 0) (upto-cong (λ w → h (suc w)) W)

  upto-zero : ∀ {f} → (∀ w → f w ≈ 0#) → ∀ W → upto f W ≈ 0#
  upto-zero h zero = h 0
  upto-zero h (suc W) = trans (+-cong (h 0) (upto-zero (λ w → h (suc w)) W)) (+-identityˡ 0#)

  upto-+ : ∀ f g W → upto (λ w → f w + g w) W ≈ upto f W + upto g W
  upto-+ f g zero = refl
  upto-+ f g (suc W) = trans (+-congˡ (upto-+ (λ w → f (suc w)) (λ w → g (suc w)) W))
    (trans (+-assoc _ _ _) (trans (+-congˡ (trans (sym (+-assoc _ _ _)) (trans (+-congʳ (+-comm _ _)) (+-assoc _ _ _))))
      (sym (+-assoc _ _ _))))

  upto-* : ∀ k f W → upto (λ w → k * f w) W ≈ k * upto f W
  upto-* k f zero = refl
  upto-* k f (suc W) = trans (+-congˡ (upto-* k (λ w → f (suc w)) W)) (sym (distribˡ k _ _))

  -- Σ_x Σ_w = Σ_w Σ_x.
  total-upto : ∀ {A : Set} (G : A → ℕ → Carrier) xs W →
    total (λ x → upto (G x) W) xs ≈ upto (λ w → total (λ x → G x w) xs) W
  total-upto G [] W = sym (upto-zero (λ w → refl) W)
  total-upto G (x ∷ xs) W = trans (+-congˡ (total-upto G xs W)) (sym (upto-+ (G x) _ W))

  ≤ᵇ-suc : ∀ k W → (suc k ≤ᵇ suc W) ≡ (k ≤ᵇ W)
  ≤ᵇ-suc zero W = E.refl
  ≤ᵇ-suc (suc k) W = E.refl

  -- Σ_{w ≤ W} [k = w]·F(w) = [k ≤ W]·F(k).
  pick : ∀ k W (F : ℕ → Carrier) → upto (λ w → [ k ≡ᵇ w ] * F w) W ≈ [ k ≤ᵇ W ] * F k
  pick zero zero F = refl
  pick (suc k) zero F = trans (zeroˡ (F 0)) (sym (zeroˡ (F (suc k))))
  pick zero (suc W) F = trans (+-congˡ (upto-zero (λ w → zeroˡ (F (suc w))) W)) (+-identityʳ _)
  pick (suc k) (suc W) F = trans (+-cong (zeroˡ (F 0)) (pick k W (λ w → F (suc w))))
    (trans (+-identityˡ _) (E.subst (λ b → [ k ≤ᵇ W ] * F (suc k) ≈ [ b ] * F (suc k)) (E.sym (≤ᵇ-suc k W)) refl))

  -- [a + b = W] = [a ≤ W]·[b = W − a].
  split : ∀ a b W → (a N.+ b ≡ᵇ W) ≡ ((a ≤ᵇ W) ∧ (b ≡ᵇ W ∸ a))
  split zero b W = E.refl
  split (suc a) b zero = E.refl
  split (suc a) b (suc W) = E.trans (split a b W) (E.cong (_∧ (b ≡ᵇ W ∸ a)) (E.sym (≤ᵇ-suc a W)))

  [∧] : ∀ x y → [ x ∧ y ] ≈ [ x ] * [ y ]
  [∧] false y = sym (zeroˡ _)
  [∧] true y = sym (*-identityˡ _)

------------------------------------------------------------------------
-- Blocks, tuples and shell polynomials

-- A finite block: its points, listed, and the size (weight) of each.
record Block : Set₁ where
  field
    Point : Set
    points : List Point
    size : Point → ℕ
open Block public

-- Binary words of length m, sized by Hamming weight.
bits : ℕ → Block
bits m = record { Point = Vector m ; points = vectors m ; size = weight }

Tuple : List Block → Set
Tuple [] = ⊤
Tuple (m ∷ ms) = Point m × Tuple ms

tuples : ∀ ms → List (Tuple ms)
tuples [] = tt ∷ []
tuples (m ∷ ms) = concatMap (λ a → map (a ,_) (tuples ms)) (points m)

-- Total size.
tweight : ∀ {ms} → Tuple ms → ℕ
tweight {[]} _ = 0
tweight {m ∷ ms} (a , v) = size m a N.+ tweight v

-- Success and failure weights of each block, as functions of the block.
Decoders : List Block → Set c
Decoders [] = U.⊤
Decoders (m ∷ ms) = (Point m → Outcome) × Decoders ms

outcomes : ∀ {ms} → Decoders ms → Tuple ms → List Outcome
outcomes {[]} _ _ = []
outcomes {m ∷ ms} (σ , σs) (a , v) = σ a ∷ outcomes σs v

-- Shell sums Gᵢ(w) and Bᵢ(w).
good bad : ∀ m → (Point m → Outcome) → ℕ → Carrier
good m σ w = total (λ a → [ size m a ≡ᵇ w ] * proj₁ (σ a)) (points m)
bad m σ w = total (λ a → [ size m a ≡ᵇ w ] * proj₂ (σ a)) (points m)

-- A shell polynomial pair (G, B): G(w) and B(w) are the coefficients of z^w.
Shell : Set c
Shell = (ℕ → Carrier) × (ℕ → Carrier)

-- [z^W u^j] Πᵢ (Gᵢ(z) + u·Bᵢ(z)), one factor at a time.
shellLaw : List Shell → ℕ → ℕ → Carrier
shellLaw [] W zero = [ 0 ≡ᵇ W ]
shellLaw [] W (suc j) = 0#
shellLaw ((G , B) ∷ ps) W zero = upto (λ w → G w * shellLaw ps (W ∸ w) zero) W
shellLaw ((G , B) ∷ ps) W (suc j) =
  upto (λ w → G w * shellLaw ps (W ∸ w) (suc j) + B w * shellLaw ps (W ∸ w) j) W

pairs : ∀ ms → Decoders ms → List Shell
pairs [] _ = []
pairs (m ∷ ms) (σ , σs) = (good m σ , bad m σ) ∷ pairs ms σs

shells : ∀ ms → Decoders ms → ℕ → ℕ → Carrier
shells ms σs = shellLaw (pairs ms σs)

------------------------------------------------------------------------
-- The theorem

private
  -- One block's contribution, as in the definition of `exactly`.
  step : Outcome → (ℕ → Carrier) → ℕ → Carrier
  step (s , f) T zero = s * T zero
  step (s , f) T (suc j) = s * T (suc j) + f * T j

  exactly-step : ∀ o os j → exactly (o ∷ os) j ≈ step o (exactly os) j
  exactly-step (s , f) os zero = refl
  exactly-step (s , f) os (suc j) = refl

  step-cong : ∀ o {T T′} → (∀ j → T j ≈ T′ j) → ∀ j → step o T j ≈ step o T′ j
  step-cong (s , f) h zero = *-congˡ (h zero)
  step-cong (s , f) h (suc j) = +-cong (*-congˡ (h (suc j))) (*-congˡ (h j))

  step-* : ∀ o k T j → step o (λ i → k * T i) j ≈ k * step o T j
  step-* (s , f) k T zero = x∙yz≈y∙xz s k (T zero)
    where open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)
  step-* (s , f) k T (suc j) = trans (+-cong (x∙yz≈y∙xz s k _) (x∙yz≈y∙xz f k _)) (sym (distribˡ k _ _))
    where open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)

  step-total : ∀ {A : Set} o (T : A → ℕ → Carrier) xs j → step o (λ i → total (λ x → T x i) xs) j ≈ total (λ x → step o (T x) j) xs
  step-total (s , f) T xs zero = sym (total-* s (λ x → T x zero) xs)
  step-total (s , f) T xs (suc j) = sym (trans (total-+ (λ x → s * T x (suc j)) (λ x → f * T x j) xs)
    (+-cong (total-* s (λ x → T x (suc j)) xs) (total-* f (λ x → T x j) xs)))

  total-*′ : ∀ m (g : Point m → Carrier) (k : Carrier) → total (λ a → g a * k) (points m) ≈ total g (points m) * k
  total-*′ m g k = trans (total-cong (λ a → *-comm (g a) k) (points m)) (trans (total-* k g (points m)) (*-comm _ _))

  -- The shell recursion in terms of `step`.
  shells-step : ∀ m ms σ σs W j → shells (m ∷ ms) (σ , σs) W j
    ≈ upto (λ w → total (λ a → [ size m a ≡ᵇ w ] * step (σ a) (shells ms σs (W ∸ w)) j) (points m)) W
  shells-step m ms σ σs W zero = upto-cong (λ w → trans
    (sym (total-*′ m (λ a → [ size m a ≡ᵇ w ] * proj₁ (σ a)) (shells ms σs (W ∸ w) zero)))
    (total-cong (λ a → *-assoc _ _ _) (points m))) W
  shells-step m ms σ σs W (suc j) = upto-cong (λ w → trans
    (+-cong (sym (total-*′ m (λ a → [ size m a ≡ᵇ w ] * proj₁ (σ a)) (shells ms σs (W ∸ w) (suc j))))
            (sym (total-*′ m (λ a → [ size m a ≡ᵇ w ] * proj₂ (σ a)) (shells ms σs (W ∸ w) j))))
    (trans (sym (total-+ _ _ (points m)))
      (total-cong (λ a → trans (+-cong (*-assoc _ _ _) (*-assoc _ _ _)) (sym (distribˡ _ _ _))) (points m)))) W

-- Σ_{|v| = W} Pr[exactly j blocks fail | v] = [z^W u^j] Πᵢ (Gᵢ + u·Bᵢ).
block-shells : ∀ ms (σs : Decoders ms) W j →
  total (λ v → [ tweight v ≡ᵇ W ] * exactly (outcomes σs v) j) (tuples ms) ≈ shells ms σs W j
block-shells [] σs W zero = trans (+-identityʳ _) (*-identityʳ _)
block-shells [] σs W (suc j) = trans (+-identityʳ _) (zeroʳ _)
block-shells (m ∷ ms) (σ , σs) W j = begin
  total (λ v → [ tweight {m ∷ ms} v ≡ᵇ W ] * exactly (outcomes {m ∷ ms} (σ , σs) v) j) (concatMap (λ a → map (a ,_) (tuples ms)) (points m))
    ≈⟨ trans (total-concatMap _ _ (points m)) (total-cong (λ a → trans (total-map _ (a ,_) (tuples ms))
         (total-cong (λ v → *-congˡ (exactly-step (σ a) (outcomes σs v) j)) (tuples ms))) (points m)) ⟩
  total (λ a → total (λ v → [ size m a N.+ tweight {ms} v ≡ᵇ W ] * step (σ a) (exactly (outcomes σs v)) j) (tuples ms)) (points m)
    ≈⟨ total-cong (λ a → inner a) (points m) ⟩
  total (λ a → [ size m a ≤ᵇ W ] * step (σ a) (shells ms σs (W ∸ size m a)) j) (points m)
    ≈⟨ total-cong (λ a → sym (pick (size m a) W (λ w → step (σ a) (shells ms σs (W ∸ w)) j))) (points m) ⟩
  total (λ a → upto (λ w → [ size m a ≡ᵇ w ] * step (σ a) (shells ms σs (W ∸ w)) j) W) (points m)
    ≈⟨ total-upto _ (points m) W ⟩
  upto (λ w → total (λ a → [ size m a ≡ᵇ w ] * step (σ a) (shells ms σs (W ∸ w)) j) (points m)) W
    ≈⟨ sym (shells-step m ms σ σs W j) ⟩
  shells (m ∷ ms) (σ , σs) W j ∎
  where
  inner : ∀ a → total (λ v → [ size m a N.+ tweight {ms} v ≡ᵇ W ] * step (σ a) (exactly (outcomes σs v)) j) (tuples ms)
              ≈ [ size m a ≤ᵇ W ] * step (σ a) (shells ms σs (W ∸ size m a)) j
  inner a = begin
    total (λ v → [ size m a N.+ tweight {ms} v ≡ᵇ W ] * step (σ a) (exactly (outcomes σs v)) j) (tuples ms)
      ≈⟨ total-cong (λ v → trans (*-congʳ (trans (E.subst (λ b → [ size m a N.+ tweight {ms} v ≡ᵇ W ] ≈ [ b ]) (split (size m a) (tweight {ms} v) W) refl)
                                                ([∧] _ _))) (trans (*-assoc _ _ _) (*-congˡ (sym (step-* (σ a) _ _ j))))) (tuples ms) ⟩
    total (λ v → [ size m a ≤ᵇ W ] * step (σ a) (λ i → [ tweight {ms} v ≡ᵇ W ∸ size m a ] * exactly (outcomes σs v) i) j) (tuples ms)
      ≈⟨ total-* _ _ (tuples ms) ⟩
    [ size m a ≤ᵇ W ] * total (λ v → step (σ a) (λ i → [ tweight {ms} v ≡ᵇ W ∸ size m a ] * exactly (outcomes σs v) i) j) (tuples ms)
      ≈⟨ *-congˡ (sym (step-total (σ a) (λ v i → [ tweight {ms} v ≡ᵇ W ∸ size m a ] * exactly (outcomes σs v) i) (tuples ms) j)) ⟩
    [ size m a ≤ᵇ W ] * step (σ a) (λ i → total (λ v → [ tweight {ms} v ≡ᵇ W ∸ size m a ] * exactly (outcomes σs v) i) (tuples ms)) j
      ≈⟨ *-congˡ (step-cong (σ a) (λ i → block-shells ms σs (W ∸ size m a) i) j) ⟩
    [ size m a ≤ᵇ W ] * step (σ a) (shells ms σs (W ∸ size m a)) j ∎

-- Σ_{j ≤ t} T(j).
sumTo : (ℕ → Carrier) → ℕ → Carrier
sumTo T zero = T 0
sumTo T (suc t) = sumTo T t + T (suc t)

-- Summed over j ≤ t: Σ_{|v| = W} Pr[at most t blocks fail | v].
block-at-most : ∀ ms (σs : Decoders ms) W t →
  total (λ v → [ tweight {ms} v ≡ᵇ W ] * atMost (outcomes σs v) t) (tuples ms) ≈ sumTo (shells ms σs W) t
block-at-most ms σs W zero = block-shells ms σs W zero
block-at-most ms σs W (suc t) = trans (total-cong (λ v → distribˡ _ _ _) (tuples ms))
  (trans (total-+ _ _ (tuples ms)) (+-cong (block-at-most ms σs W t) (block-shells ms σs W (suc t))))

------------------------------------------------------------------------
-- The shell law as a sum over size compositions

-- Σ_{w₁ + … + w_k = W} F((G₁(w₁), B₁(w₁)), …, (G_k(w_k), B_k(w_k))).
compose : List Shell → ℕ → (List Outcome → Carrier) → Carrier
compose [] W F = [ 0 ≡ᵇ W ] * F []
compose ((G , B) ∷ ps) W F = upto (λ w → compose ps (W ∸ w) (λ os → F ((G w , B w) ∷ os))) W

private
  compose-cong : ∀ ps W {F F′} → (∀ os → F os ≈ F′ os) → compose ps W F ≈ compose ps W F′
  compose-cong [] W h = *-congˡ (h [])
  compose-cong ((G , B) ∷ ps) W h = upto-cong (λ w → compose-cong ps (W ∸ w) (λ os → h _)) W

  compose-+ : ∀ ps W F F′ → compose ps W (λ os → F os + F′ os) ≈ compose ps W F + compose ps W F′
  compose-+ [] W F F′ = distribˡ _ _ _
  compose-+ ((G , B) ∷ ps) W F F′ = trans (upto-cong (λ w → compose-+ ps (W ∸ w) _ _) W) (upto-+ _ _ W)

  compose-* : ∀ ps W k F → compose ps W (λ os → k * F os) ≈ k * compose ps W F
  compose-* [] W k F = x∙yz≈y∙xz _ k _
    where open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)
  compose-* ((G , B) ∷ ps) W k F = trans (upto-cong (λ w → compose-* ps (W ∸ w) k _) W) (upto-* k _ W)

  compose-step : ∀ ps W o (T : List Outcome → ℕ → Carrier) j →
    compose ps W (λ os → step o (T os) j) ≈ step o (λ i → compose ps W (λ os → T os i)) j
  compose-step ps W (s , f) T zero = compose-* ps W s _
  compose-step ps W (s , f) T (suc j) = trans (compose-+ ps W _ _) (+-cong (compose-* ps W s _) (compose-* ps W f _))

  shellLaw-step : ∀ G B ps W j → shellLaw ((G , B) ∷ ps) W j ≈ upto (λ w → step (G w , B w) (shellLaw ps (W ∸ w)) j) W
  shellLaw-step G B ps W zero = refl
  shellLaw-step G B ps W (suc j) = refl

-- [z^W u^j] Πᵢ (Gᵢ + u·Bᵢ) = Σ_{w₁ + … + w_k = W} Pr[exactly j failures] for
-- independent blocks with success and failure weights (Gᵢ(wᵢ), Bᵢ(wᵢ)).
shellLaw-compose : ∀ ps W j → shellLaw ps W j ≈ compose ps W (λ os → exactly os j)
shellLaw-compose [] W zero = sym (*-identityʳ _)
shellLaw-compose [] W (suc j) = sym (zeroʳ _)
shellLaw-compose ((G , B) ∷ ps) W j = trans (shellLaw-step G B ps W j) (upto-cong (λ w → sym (trans
  (compose-cong ps (W ∸ w) (λ os → exactly-step (G w , B w) os j))
  (trans (compose-step ps (W ∸ w) (G w , B w) (λ os → exactly os) j)
         (step-cong (G w , B w) (λ i → sym (shellLaw-compose ps (W ∸ w) i)) j)))) W)

sumTo-compose : ∀ ps W t → sumTo (shellLaw ps W) t ≈ compose ps W (λ os → atMost os t)
sumTo-compose ps W zero = shellLaw-compose ps W zero
sumTo-compose ps W (suc t) = trans (+-cong (sumTo-compose ps W t) (shellLaw-compose ps W (suc t)))
  (sym (compose-+ ps W (λ os → atMost os t) (λ os → exactly os (suc t))))

------------------------------------------------------------------------
-- Monotonicity in the shell polynomials

module Bounds {ℓ′} (O : Ordered ℓ′) where
  open Ordered O
  open FC.Bounds O using (Improves; _∷_; Nonnegative; atMost-improve)

  NonnegShells : List Shell → Set ℓ′
  NonnegShells [] = U.⊤
  NonnegShells ((G , B) ∷ ps) = (∀ w → 0# ≤ G w) × (∀ w → 0# ≤ B w) × NonnegShells ps

  -- One shell pair improved: (G, B + d) ↦ (G + d, B) with d ≥ 0.
  data ShellImproves : List Shell → List Shell → Set (c ⊔ ℓ ⊔ ℓ′) where
    []  : ShellImproves [] []
    _∷_ : ∀ {G B d : ℕ → Carrier} {ps ps′} → (∀ w → 0# ≤ d w) → ShellImproves ps ps′ →
          ShellImproves ((G , λ w → B w + d w) ∷ ps) (((λ w → G w + d w) , B) ∷ ps′)

  private
    indicator-nonneg : ∀ b → 0# ≤ [ b ]
    indicator-nonneg true = 0≤1
    indicator-nonneg false = ≤-reflexive refl

    upto-mono : ∀ {f g} → (∀ w → f w ≤ g w) → ∀ W → upto f W ≤ upto g W
    upto-mono h zero = h 0
    upto-mono h (suc W) = +-mono (h 0) (upto-mono (λ w → h (suc w)) W)

    compose-rel : ∀ {ps ps′} → ShellImproves ps ps′ → NonnegShells ps → NonnegShells ps′ → ∀ W {F F′} →
      (∀ {os os′} → Improves os os′ → Nonnegative os → Nonnegative os′ → F os ≤ F′ os′) →
      compose ps W F ≤ compose ps′ W F′
    compose-rel [] _ _ W h = *-mono-nonneg (indicator-nonneg (0 ≡ᵇ W)) (h Improves.[] _ _)
    compose-rel (d≥0 ∷ imp) (G≥0 , Bd≥0 , nn) (Gd≥0 , B≥0 , nn′) W h = upto-mono (λ w →
      compose-rel imp nn nn′ (W ∸ w) (λ i n n′ → h (d≥0 w ∷ i) (G≥0 w , Bd≥0 w , n) (Gd≥0 w , B≥0 w , n′))) W

  -- Improving the shell pairs does not decrease [z^W] Σ_{j ≤ t} [u^j] Πᵢ (Gᵢ + u·Bᵢ).
  shell-improve : ∀ {ps ps′} → ShellImproves ps ps′ → NonnegShells ps → NonnegShells ps′ →
    ∀ W t → sumTo (shellLaw ps W) t ≤ sumTo (shellLaw ps′ W) t
  shell-improve {ps} {ps′} imp nn nn′ W t = ≤-trans (≤-reflexive (sumTo-compose ps W t))
    (≤-trans (compose-rel imp nn nn′ W (λ i n n′ → atMost-improve i n n′ t)) (≤-reflexive (sym (sumTo-compose ps′ W t))))
