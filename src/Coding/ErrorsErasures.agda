{-# OPTIONS --safe --without-K #-}
-- Errors-and-erasures decoding over any alphabet with decidable equality.
--
-- An erasure pattern S marks positions to ignore. For a received word r
-- and a candidate c, E(S, r, c) counts the unerased positions where they
-- differ (`errors`). For two candidates c, c′,
--   d(c, c′) ≤ E(S, r, c) + E(S, r, c′) + |S|                  (`spread`),
-- so 2E(S, r, c) + |S| < d and 2E(S, r, c′) + |S| < d force c = c′ for a
-- code of minimum distance ≥ d (`unique`). Errors-only decoding is S = ∅.
-- Reference: Forney, "Generalized minimum distance decoding", IEEE Trans.
-- Inf. Theory 12 (1966); Cai and Zhang, arXiv:2603.20156, §II.
open import Relation.Binary.Definitions using (DecidableEquality)
module Coding.ErrorsErasures {a} {A : Set a} (_≟_ : DecidableEquality A) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; cong; cong₂; sym; trans)
open import Relation.Nullary.Decidable using (yes; no)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Coding.HammingDistance _≟_ using (miss; distance; miss-triangle)
open import Coding.UniqueDecoding _≟_ using (module Code)

-- Number of erased positions.
size : ∀ {n} → Vec Bool n → ℕ
size [] = 0
size (s ∷ S) = (if s then 1 else 0) + size S

-- Mismatches outside the erasures.
errors : ∀ {n} → Vec Bool n → Vec A n → Vec A n → ℕ
errors [] [] [] = 0
errors (s ∷ S) (x ∷ r) (y ∷ c) = (if s then 0 else miss x y) + errors S r c

private
  miss≤1 : ∀ x y → miss x y ≤ 1
  miss≤1 x y with x ≟ y
  ... | yes _ = z≤n
  ... | no _ = s≤s z≤n

  -- One coordinate.
  local : ∀ s x y z → miss y z ≤ (if s then 0 else miss x y) + (if s then 0 else miss x z) + (if s then 1 else 0)
  local true x y z = miss≤1 y z
  local false x y z = subst (miss y z ≤_) (sym (N.+-identityʳ _)) (miss-triangle y z x)

  shuffle : ∀ a b c d e f → (a + b + c) + (d + e + f) ≡ (a + d) + (b + e) + (c + f)
  shuffle = solve-∀

spread : ∀ {n} (S : Vec Bool n) (r c c′ : Vec A n) → distance c c′ ≤ errors S r c + errors S r c′ + size S
spread [] [] [] [] = z≤n
spread (s ∷ S) (x ∷ r) (y ∷ c) (z ∷ c′) =
  subst (miss y z + distance c c′ ≤_) (shuffle (if s then 0 else miss x y) (if s then 0 else miss x z) (if s then 1 else 0) (errors S r c) (errors S r c′) (size S))
    (N.+-mono-≤ (local s x y z) (spread S r c c′))

-- Two candidates both within the errors-and-erasures radius coincide.
module Unique {m k} {M : Set m} (encode : M → Vec A k) where
  open Code encode using (DistanceAtLeast)

  unique : ∀ d → DistanceAtLeast d → ∀ (S : Vec Bool k) r x y →
    errors S r (encode x) + errors S r (encode x) + size S < d →
    errors S r (encode y) + errors S r (encode y) + size S < d → x ≡ y
  unique d far S r x y bx by = far x y (N.≤-<-trans (spread S r (encode x) (encode y)) half)
    where
    -- E₁ + E₂ + s < d from 2E₁ + s < d and 2E₂ + s < d.
    half : errors S r (encode x) + errors S r (encode y) + size S < d
    half = average (errors S r (encode x)) (errors S r (encode y)) (size S) d bx by
      where
      average : ∀ a b s d → a + a + s < d → b + b + s < d → a + b + s < d
      average a b s d p q with N.≤-total a b
      ... | inj₁ a≤b = N.≤-<-trans (N.+-monoˡ-≤ s (N.+-monoˡ-≤ b a≤b)) q
      ... | inj₂ b≤a = N.≤-<-trans (N.+-monoˡ-≤ s (N.+-monoʳ-≤ a b≤a)) p

------------------------------------------------------------------------
-- Weighted (Forney) distance with rational reliabilities ρⱼ = pⱼ/Q,
-- pⱼ ≤ Q. Scaled by Q, position j costs Q − pⱼ if rⱼ = cⱼ and Q + pⱼ
-- otherwise (`cost`); W = Σⱼ cost (`weighted`). Where c and c′ differ, at
-- most one agrees with r, so their costs sum to ≥ 2Q:
--   W(c) + W(c′) ≥ 2Q·d(c, c′)                                  (`pair`).
-- Hence W(c) < Q·d and W(c′) < Q·d force c = c′ (`Weighted.unique`).

open import Data.Nat.Base using (_*_; _∸_)

cost : ℕ → ℕ → A → A → ℕ
cost Q p x y with x ≟ y
... | yes _ = Q ∸ p
... | no _ = Q + p

weighted : ∀ {n} → ℕ → Vec ℕ n → Vec A n → Vec A n → ℕ
weighted Q [] [] [] = 0
weighted Q (p ∷ ps) (x ∷ r) (y ∷ c) = cost Q p x y + weighted Q ps r c

private
  two : ∀ Q p → p ≤ Q → Q + Q ≡ (Q ∸ p) + (Q + p)
  two Q p p≤Q = trans
    (cong (_+ Q) (sym (N.m∸n+n≡m p≤Q)))
    (trans (N.+-assoc (Q ∸ p) p Q) (cong ((Q ∸ p) +_) (N.+-comm p Q)))

  -- One coordinate: 2Q·[y ≠ z] ≤ cost(y) + cost(z).
  pair-local : ∀ Q p x y z → p ≤ Q → (Q + Q) * miss y z ≤ cost Q p x y + cost Q p x z
  pair-local Q p x y z p≤Q with y ≟ z | x ≟ y | x ≟ z
  ... | yes _ | _ | _ = N.≤-trans (N.≤-reflexive (N.*-zeroʳ (Q + Q))) z≤n
  ... | no ne | yes xy | yes xz with () ← ne (trans (sym xy) xz)
  ... | no _ | yes _ | no _ = subst (_≤ (Q ∸ p) + (Q + p)) (sym (N.*-identityʳ (Q + Q)))
          (N.≤-reflexive (two Q p p≤Q))
  ... | no _ | no _ | yes _ = subst (_≤ (Q + p) + (Q ∸ p)) (sym (N.*-identityʳ (Q + Q)))
          (N.≤-reflexive (trans (two Q p p≤Q) (N.+-comm (Q ∸ p) (Q + p))))
  ... | no _ | no _ | no _ = subst (_≤ (Q + p) + (Q + p)) (sym (N.*-identityʳ (Q + Q)))
          (N.+-mono-≤ (N.m≤m+n Q p) (N.m≤m+n Q p))

  shuffle₂ : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  shuffle₂ = solve-∀

-- Reliabilities bounded by Q.
data Bounded (Q : ℕ) : ∀ {n} → Vec ℕ n → Set where
  [] : Bounded Q []
  _∷_ : ∀ {n p} {ps : Vec ℕ n} → p ≤ Q → Bounded Q ps → Bounded Q (p ∷ ps)

pair : ∀ {n} Q (ps : Vec ℕ n) → Bounded Q ps → ∀ (r c c′ : Vec A n) →
  (Q + Q) * distance c c′ ≤ weighted Q ps r c + weighted Q ps r c′
pair Q [] [] [] [] [] = subst (_≤ 0) (sym (N.*-zeroʳ (Q + Q))) z≤n
pair Q (p ∷ ps) (b ∷ bs) (x ∷ r) (y ∷ c) (z ∷ c′) =
  N.≤-trans (N.≤-reflexive (N.*-distribˡ-+ (Q + Q) (miss y z) (distance c c′)))
    (subst ((Q + Q) * miss y z + (Q + Q) * distance c c′ ≤_)
      (shuffle₂ (cost Q p x y) (cost Q p x z) (weighted Q ps r c) (weighted Q ps r c′))
      (N.+-mono-≤ (pair-local Q p x y z b) (pair Q ps bs r c c′)))

module Weighted {m k} {M : Set m} (encode : M → Vec A k) where
  open Code encode using (DistanceAtLeast)

  unique : ∀ d → DistanceAtLeast d → ∀ Q (ps : Vec ℕ k) → Bounded Q ps → ∀ r x y →
    weighted Q ps r (encode x) < Q * d → weighted Q ps r (encode y) < Q * d → x ≡ y
  unique d far Q ps b r x y wx wy = far x y (N.*-cancelˡ-< (Q + Q) _ d (N.≤-<-trans (pair Q ps b r (encode x) (encode y))
    (N.<-≤-trans (N.+-mono-< wx wy) (N.≤-reflexive (sym (N.*-distribʳ-+ d Q Q))))))

------------------------------------------------------------------------
-- Weighted completeness. For thresholds h = 1, …, Q erase
-- S_h = {j : pⱼ < h} (`mask`); these sets are nested and ordered by
-- reliability. Position j is erased for Q − pⱼ thresholds and kept for
-- pⱼ, so it contributes Q − pⱼ + 2pⱼ·[rⱼ ≠ cⱼ] = cost to the sum:
--   Σ_{h=1}^{Q} (2E(S_h, r, c) + |S_h|) = W(c)                  (`thresholds`).
-- If W(c) < Q·d, some threshold has 2E(S_h, r, c) + |S_h| < d
-- (`complete`): an errors-and-erasures trial at S_h returns c.

open import Data.Nat.Base using (_<ᵇ_)
import Data.Bool.Base
open import Data.Vec.Base using (map)
open import Data.Product.Base using (Σ; _×_; _,_)
import Data.Empty

mask : ∀ {n} → ℕ → Vec ℕ n → Vec Bool n
mask h ps = map (λ p → p <ᵇ h) ps

-- 2E(S, r, c) + |S|.
budget : ∀ {n} → Vec Bool n → Vec A n → Vec A n → ℕ
budget S r c = errors S r c + errors S r c + size S

-- Σ_{h=1}^{Q} f h.
upto : (ℕ → ℕ) → ℕ → ℕ
upto f zero = 0
upto f (suc Q) = upto f Q + f (suc Q)

private
  upto-+ : ∀ f g Q → upto (λ h → f h + g h) Q ≡ upto f Q + upto g Q
  upto-+ f g zero = refl
  upto-+ f g (suc Q) = trans (cong (_+ (f (suc Q) + g (suc Q))) (upto-+ f g Q))
    (shuffle₂ (upto f Q) (upto g Q) (f (suc Q)) (g (suc Q)))

  upto-const : ∀ b Q → upto (λ _ → b) Q ≡ Q * b
  upto-const b zero = refl
  upto-const b (suc Q) = trans (cong (_+ b) (upto-const b Q)) (N.+-comm (Q * b) b)

  -- Below the threshold every term is b.
  upto-below : ∀ p a b Q → Q ≤ p → upto (λ h → if p <ᵇ h then a else b) Q ≡ Q * b
  upto-below p a b zero _ = refl
  upto-below p a b (suc Q) sQ≤p with p <ᵇ suc Q in lt
  ... | true with () ← N.<⇒≱ (N.<ᵇ⇒< p (suc Q) (subst Data.Bool.Base.T (sym lt) _)) sQ≤p
  ... | false = trans (cong (_+ b) (upto-below p a b Q (N.≤-trans (N.n≤1+n Q) sQ≤p))) (N.+-comm (Q * b) b)

  -- Σ_{h=1}^{Q} (if p < h then a else b) = (Q − p)a + pb for p ≤ Q.
  upto-split : ∀ p a b Q → p ≤ Q → upto (λ h → if p <ᵇ h then a else b) Q ≡ (Q ∸ p) * a + p * b
  upto-split p a b Q p≤Q with N.m≤n⇒m<n∨m≡n p≤Q
  ... | inj₂ refl = trans (upto-below p a b p N.≤-refl) (cong (_+ p * b) (sym (cong (_* a) (N.n∸n≡0 p))))
  upto-split p a b (suc Q) p≤Q | inj₁ (s≤s p≤Q′) with p <ᵇ suc Q in lt
  ... | true = trans (cong (_+ a) (upto-split p a b Q p≤Q′))
      (trans (shuffle₃ ((Q ∸ p) * a) (p * b) a) (cong (_+ p * b) (cong (_* a) (sym (N.+-∸-assoc 1 p≤Q′)))))
    where
    shuffle₃ : ∀ x y z → x + y + z ≡ z + x + y
    shuffle₃ = solve-∀
  ... | false with () ← subst Data.Bool.Base.T lt (N.<⇒<ᵇ (s≤s p≤Q′))

  -- One coordinate's thresholds sum to its cost.
  coordinate : ∀ Q p x y → p ≤ Q →
    upto (λ h → (if p <ᵇ h then 0 else miss x y) + (if p <ᵇ h then 0 else miss x y) + (if p <ᵇ h then 1 else 0)) Q ≡ cost Q p x y
  coordinate Q p x y p≤Q = trans (upto-cong Q pt) (trans (upto-split p 1 (miss x y + miss x y) Q p≤Q) (fin (x ≟ y)))
    where
    pt : ∀ h → (if p <ᵇ h then 0 else miss x y) + (if p <ᵇ h then 0 else miss x y) + (if p <ᵇ h then 1 else 0)
             ≡ (if p <ᵇ h then 1 else miss x y + miss x y)
    pt h with p <ᵇ h
    ... | true = refl
    ... | false = N.+-identityʳ _
    upto-cong : ∀ Q {f g : ℕ → ℕ} → (∀ h → f h ≡ g h) → upto f Q ≡ upto g Q
    upto-cong zero e = refl
    upto-cong (suc Q) e = cong₂′ (upto-cong Q e) (e (suc Q))
      where cong₂′ = Relation.Binary.PropositionalEquality.cong₂ _+_
            import Relation.Binary.PropositionalEquality
    fin : Relation.Nullary.Decidable.Dec (x ≡ y) → (Q ∸ p) * 1 + p * (miss x y + miss x y) ≡ cost Q p x y
    fin _ with x ≟ y
    ... | yes _ = trans (cong₂ _+_ (N.*-identityʳ (Q ∸ p)) (N.*-zeroʳ p)) (N.+-identityʳ (Q ∸ p))
    ... | no _ = trans (cong₂ _+_ (N.*-identityʳ (Q ∸ p)) (N.*-comm p 2)) (trans (cong ((Q ∸ p) +_) (cong (p +_) (N.+-identityʳ p)))
                   (trans (sym (N.+-assoc (Q ∸ p) p p)) (cong (_+ p) (N.m∸n+n≡m p≤Q))))
    import Relation.Nullary.Decidable

thresholds : ∀ {n} Q (ps : Vec ℕ n) → Bounded Q ps → ∀ (r c : Vec A n) →
  upto (λ h → budget (mask h ps) r c) Q ≡ weighted Q ps r c
thresholds Q [] [] [] [] = upto-zero Q
  where
  upto-zero : ∀ Q → upto (λ _ → 0) Q ≡ 0
  upto-zero zero = refl
  upto-zero (suc Q) = N.+-identityʳ (upto (λ _ → 0) Q) ⟨ trans ⟩ upto-zero Q
    where open import Function.Base using (_⟨_⟩_)
thresholds Q (p ∷ ps) (b ∷ bs) (x ∷ r) (y ∷ c) =
  trans (upto-cong′ Q (λ h → split h))
    (trans (upto-+ (λ h → (if p <ᵇ h then 0 else miss x y) + (if p <ᵇ h then 0 else miss x y) + (if p <ᵇ h then 1 else 0))
                   (λ h → budget (mask h ps) r c) Q)
      (cong₂ _+_ (coordinate Q p x y b) (thresholds Q ps bs r c)))
  where
  upto-cong′ : ∀ Q {f g : ℕ → ℕ} → (∀ h → f h ≡ g h) → upto f Q ≡ upto g Q
  upto-cong′ zero e = refl
  upto-cong′ (suc Q) e = cong₂ _+_ (upto-cong′ Q e) (e (suc Q))
  split : ∀ h → budget (mask h (p ∷ ps)) (x ∷ r) (y ∷ c)
              ≡ ((if p <ᵇ h then 0 else miss x y) + (if p <ᵇ h then 0 else miss x y) + (if p <ᵇ h then 1 else 0)) + budget (mask h ps) r c
  split h = shuffle₄ (if p <ᵇ h then 0 else miss x y) (errors (mask h ps) r c) (if p <ᵇ h then 1 else 0) (size (mask h ps))
    where
    shuffle₄ : ∀ e E s S → (e + E) + (e + E) + (s + S) ≡ (e + e + s) + (E + E + S)
    shuffle₄ = solve-∀

-- Some threshold trial is within the errors-and-erasures radius.
complete : ∀ {n} Q d (ps : Vec ℕ n) → Bounded Q ps → ∀ (r c : Vec A n) →
  weighted Q ps r c < Q * d → Σ ℕ (λ h → suc h ≤ Q × budget (mask (suc h) ps) r c < d)
complete Q d ps b r c w = search Q (subst (_< Q * d) (sym (thresholds Q ps b r c)) w)
  where
  search : ∀ Q′ → upto (λ h → budget (mask h ps) r c) Q′ < Q′ * d → Σ ℕ (λ h → suc h ≤ Q′ × budget (mask (suc h) ps) r c < d)
  search zero ()
  search (suc Q′) lt with N.<-≤-connex (budget (mask (suc Q′) ps) r c) d
  ... | inj₁ small = Q′ , N.≤-refl , small
  ... | inj₂ big = let h , h≤ , ok = search Q′ (N.+-cancelʳ-< _ _ _ (N.<-≤-trans lt′ (N.≤-reflexive (N.+-comm d (Q′ * d)))))
                   in h , N.m≤n⇒m≤1+n h≤ , ok
    where
    -- upto Q′ + d ≤ upto Q′ + B < (1 + Q′)d = d + Q′d.
    lt′ : upto (λ h → budget (mask h ps) r c) Q′ + d < d + Q′ * d
    lt′ = N.≤-<-trans (N.+-monoʳ-≤ _ big) lt

------------------------------------------------------------------------
-- Generalized minimum-distance decoding as a combinator.
--
-- Given any errors-and-erasures decoder `ee` that is complete within the
-- radius (2E + |S| < d ⇒ ee S r = just x), `gmd` tries S_h for
-- h = Q, Q − 1, …, 1 and returns the first candidate whose weighted
-- distance is below Q·d. If the sent word has W < Q·d, `gmd` returns it
-- (`gmd-correct`): `complete` provides a trial that finds it and
-- `Weighted.unique` rules out every other accepted candidate. A trial
-- passing its own radius check is not enough (see
-- `Coding.Examples.ErrorsErasures`).

open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (_≡ᵇ_)

module GMD {m k} {M : Set m} (encode : M → Vec A k) (d : ℕ) (far : Code.DistanceAtLeast encode d)
           (ee : Vec Bool k → Vec A k → Maybe M)
           (ee-complete : ∀ S r x → budget S r (encode x) < d → ee S r ≡ just x) where

  accept : ℕ → Vec ℕ k → Vec A k → Maybe M → Maybe M
  accept Q ps r nothing = nothing
  accept Q ps r (just y) = if weighted Q ps r (encode y) <ᵇ Q * d then just y else nothing

  -- Trials h = H, …, 1; first accepted candidate.
  scan : ℕ → ℕ → Vec ℕ k → Vec A k → Maybe M
  scan Q zero ps r = nothing
  scan Q (suc h) ps r with accept Q ps r (ee (mask (suc h) ps) r)
  ... | just y = just y
  ... | nothing = scan Q h ps r

  gmd : ℕ → Vec ℕ k → Vec A k → Maybe M
  gmd Q = scan Q Q

  private
    -- An accepted candidate passes the weighted test.
    accepted : ∀ Q ps r o y → accept Q ps r o ≡ just y → weighted Q ps r (encode y) < Q * d
    accepted Q ps r (just y′) y e with weighted Q ps r (encode y′) <ᵇ Q * d in lt
    accepted Q ps r (just y′) y refl | true = N.<ᵇ⇒< _ _ (subst Data.Bool.Base.T (sym lt) _)

    -- Whatever scan returns passes the weighted test.
    scan-sound : ∀ Q h ps r y → scan Q h ps r ≡ just y → weighted Q ps r (encode y) < Q * d
    scan-sound Q (suc h) ps r y e with accept Q ps r (ee (mask (suc h) ps) r) in a
    scan-sound Q (suc h) ps r y refl | just y′ = accepted Q ps r (ee (mask (suc h) ps) r) y′ a
    ... | nothing = scan-sound Q h ps r y e

    -- If trial h′ ≤ h accepts x, scan returns something.
    scan-finds : ∀ Q h ps r x h′ → h′ ≤ h → 1 ≤ h′ → accept Q ps r (ee (mask h′ ps) r) ≡ just x →
      Σ M (λ y → scan Q h ps r ≡ just y)
    scan-finds Q zero ps r x zero z≤n () acc
    scan-finds Q (suc h) ps r x h′ h′≤ one acc with accept Q ps r (ee (mask (suc h) ps) r) in a
    ... | just y = y , refl
    ... | nothing with N.m≤n⇒m<n∨m≡n h′≤
    ...   | inj₁ (s≤s h′≤h) = scan-finds Q h ps r x h′ h′≤h one acc
    ...   | inj₂ refl with () ← trans (sym a) acc

  gmd-correct : ∀ Q (ps : Vec ℕ k) → Bounded Q ps → ∀ r x → weighted Q ps r (encode x) < Q * d → gmd Q ps r ≡ just x
  gmd-correct Q ps b r x w with complete Q d ps b r (encode x) w
  ... | h′ , h′≤Q , small =
    let y , found = scan-finds Q Q ps r x (suc h′) h′≤Q (s≤s z≤n) acc
    in trans found (cong just (Weighted.unique encode d far Q ps b r y x (scan-sound Q Q ps r y found) w))
    where
    acc : accept Q ps r (ee (mask (suc h′) ps) r) ≡ just x
    acc rewrite ee-complete (mask (suc h′) ps) r x small with weighted Q ps r (encode x) <ᵇ Q * d in lt
    ... | true = refl
    ... | false with () ← subst Data.Bool.Base.T lt (N.<⇒<ᵇ w)

------------------------------------------------------------------------
-- Concatenated codes. An inner decoder of minimum distance D returns, for
-- outer position j, a symbol rⱼ at distance δⱼ from the received inner
-- block, which had eⱼ bit errors. Then δⱼ ≤ eⱼ (the sent inner codeword
-- is at distance eⱼ), and if rⱼ is wrong, D ≤ eⱼ + δⱼ (two distinct inner
-- codewords). With reliability pⱼ = D ∸ 2δⱼ, i.e. ρⱼ = max(0, 1 − 2δⱼ/D),
-- position j costs at most 2eⱼ (`inner-cost`, scaled by Q = D). So
-- 2·Σⱼ eⱼ < D·d gives W < D·d, and GMD decodes correctly
-- (`GMD.gmd-correct`). Derived in the arXiv:2603.20156 report; the paper
-- itself uses max-correlation reliabilities.

reliability : ℕ → ℕ → ℕ
reliability D δ = D ∸ (δ + δ)

private
  back : ∀ m t → m ∸ (m ∸ t) ≤ t
  back m t with N.≤-total t m
  ... | inj₁ t≤m = N.≤-reflexive (N.m∸[m∸n]≡n t≤m)
  ... | inj₂ m≤t = N.≤-trans (N.≤-reflexive (cong (m ∸_) (N.m≤n⇒m∸n≡0 m≤t))) m≤t

  regroup : ∀ e δ → (e + δ) + (e + δ) ≡ (e + e) + (δ + δ)
  regroup = solve-∀

inner-cost : ∀ D δ e x y → δ ≤ e → ((x ≡ y → Data.Empty.⊥) → D ≤ e + δ) → cost D (reliability D δ) x y ≤ e + e
inner-cost D δ e x y δ≤e wrong with x ≟ y
... | yes _ = N.≤-trans (back D (δ + δ)) (N.+-mono-≤ δ≤e δ≤e)
... | no ne with N.≤-total (δ + δ) D
...   | inj₁ t≤D = N.≤-trans (N.≤-reflexive (sym (N.+-∸-assoc D t≤D)))
          (N.≤-trans (N.∸-monoˡ-≤ (δ + δ) (N.+-mono-≤ (wrong ne) (wrong ne)))
            (N.≤-reflexive (trans (cong (_∸ (δ + δ)) (regroup e δ)) (N.m+n∸n≡m (e + e) (δ + δ)))))
...   | inj₂ D≤t = N.≤-trans (N.≤-reflexive (trans (cong (D +_) (N.m≤n⇒m∸n≡0 D≤t)) (N.+-identityʳ D)))
          (N.≤-trans (wrong ne) (N.+-monoʳ-≤ e δ≤e))

-- Summed over the outer positions.
total-errors : ∀ {n} → Vec ℕ n → ℕ
total-errors [] = 0
total-errors (e ∷ es) = e + total-errors es

data Inner (D : ℕ) : ∀ {n} → Vec ℕ n → Vec ℕ n → Vec A n → Vec A n → Set a where
  [] : Inner D [] [] [] []
  _∷_ : ∀ {n δ e x y} {δs es : Vec ℕ n} {r c : Vec A n} →
    δ ≤ e × ((x ≡ y → Data.Empty.⊥) → D ≤ e + δ) → Inner D δs es r c → Inner D (δ ∷ δs) (e ∷ es) (x ∷ r) (y ∷ c)

concatenated-cost : ∀ {n} D (δs es : Vec ℕ n) r c → Inner D δs es r c →
  weighted D (map (reliability D) δs) r c ≤ total-errors es + total-errors es
concatenated-cost D [] [] [] [] [] = z≤n
concatenated-cost D (δ ∷ δs) (e ∷ es) (x ∷ r) (y ∷ c) ((δ≤e , wrong) ∷ rest) =
  N.≤-trans (N.+-mono-≤ (inner-cost D δ e x y δ≤e wrong) (concatenated-cost D δs es r c rest))
    (N.≤-reflexive (shuffle₂ e e (total-errors es) (total-errors es)))

reliability-bounded : ∀ {n} D (δs : Vec ℕ n) → Bounded D (map (reliability D) δs)
reliability-bounded D [] = []
reliability-bounded D (δ ∷ δs) = N.m∸n≤m D (δ + δ) ∷ reliability-bounded D δs

-- Deterministic guarantee: 2·(total inner bit errors) < D·d ⇒ GMD with
-- reliabilities D ∸ 2δⱼ returns the sent message. For HQC v5 (duplicated
-- RM(1,7), D = 64·multiplicity; RS(n, k) with d = n − k + 1) the bound is
--   HQC-1: D = 192, d = 31: fewer than 2976 bit errors in the 17664 used bits;
--   HQC-3: D = 320, d = 33: fewer than 5280;
--   HQC-5: D = 320, d = 59: fewer than 9440.
-- This is a worst-case radius, about twice the hard-decision radius D·d/4;
-- it says nothing about the probability of exceeding it.
module Concatenated {m k} {M : Set m} (encode : M → Vec A k) (d : ℕ) (far : Code.DistanceAtLeast encode d)
                    (ee : Vec Bool k → Vec A k → Maybe M)
                    (ee-complete : ∀ S r x → budget S r (encode x) < d → ee S r ≡ just x) where
  open GMD encode d far ee ee-complete using (gmd; gmd-correct)

  concatenated : ∀ D (δs es : Vec ℕ k) r x → Inner D δs es r (encode x) →
    total-errors es + total-errors es < D * d → gmd D (map (reliability D) δs) r ≡ just x
  concatenated D δs es r x inner lt =
    gmd-correct D (map (reliability D) δs) (reliability-bounded D δs) r x
      (N.≤-<-trans (concatenated-cost D δs es r (encode x) inner) lt)
